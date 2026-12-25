import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_06_ValidateInput
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_06_DenseReadWord
import Batteries.Tactic.OpenPrivate
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fin.Tuple.Basic

namespace JointGeometry.ReplacementReduction.DensePrinting

open Specs.JointGeometry
open Specs.JointGeometry.BinaryModel
open Specs.JointGeometry.ReplacementReduction
open Specs.JointGeometry.Transducers


/-- Sum every record for a variable, including repeated occurrences. -/
def multiplicity {n : ℕ} (w : WordData n) (i : Fin n) : ℕ :=
  (w.map fun (j, e) => if j = i then e else 0).sum

theorem multiplicity_eq_value {n : ℕ} (w : WordData n) (i : Fin n) :
    multiplicity w i = w.value i := by
  induction w with
  | nil => simp [multiplicity, WordData.value]
  | cons p w ih =>
    obtain ⟨j, e⟩ := p
    change (if j = i then e else 0) + multiplicity w i =
      ((Finsupp.single j e + WordData.value w : Fin n →₀ ℕ) i)
    rw [ih, Finsupp.add_apply]
    by_cases h : j = i <;> simp [h]

private theorem weight_eq_length {n : ℕ} (w : WordData n) :
    weight w = WordDefs.length w.value := by
  change weight w = Finsupp.degree w.value
  induction w with
  | nil => rfl
  | cons p ps ih =>
    change p.2 + weight ps = Finsupp.degree (Finsupp.single p.1 p.2 + WordData.value ps)
    rw [map_add, Finsupp.degree_single, ih]

abbrev occurrences {n : ℕ} (w : WordData n) : List (Fin n) :=
  Specs.JointGeometry.DenseReadWord.occurrences w

theorem occurrences_length {n : ℕ} (w : WordData n) :
    (occurrences w).length = WordDefs.length w.value := by
  rw [← weight_eq_length]
  induction w with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨i, e⟩
    simp [occurrences, DenseReadWord.occurrences, weight]

theorem occurrences_count {n : ℕ} (w : WordData n) (i : Fin n) :
    (occurrences w).count i = multiplicity w i := by
  induction w with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨j, e⟩
    simp only [occurrences, DenseReadWord.occurrences, multiplicity] at ih
    by_cases h : j = i <;> simp [occurrences, DenseReadWord.occurrences, multiplicity, List.count_replicate, h, ih]


abbrev matchFlag {k : ℕ} (i : Fin k) (v : View k) : Bool := v.2 i == some true

section DigitLoop

variable {k : ℕ}

/-- Move a unary token from the loop counter to the current digit. -/
private def nextDigit {k : ℕ} (remaining digit : Fin k) : Program k :=
  .edit fun _ => popPush remaining digit true

def nextDigitState (remaining digit : Fin k) (r : Registers k) : Registers k :=
  {r with stack := Function.update (Function.update r.stack remaining (r.stack remaining).tail) digit (true :: r.stack digit)}

private theorem nextDigit_executes (x : Bits) (remaining digit : Fin k)
    (hne : remaining ≠ digit) (r : Registers k) :
    (nextDigit remaining digit).Executes x r (nextDigitState remaining digit r) 1 := by
  have h : (popPush remaining digit true).apply r = nextDigitState remaining digit r := by
    simp only [popPush, Edit.apply, nextDigitState, Move.offset, Int.add_zero, Option.elim_none]
    congr 1
    funext j
    by_cases hr : j = remaining
    · subst j
      simp [hne, Function.update, StackChange.apply]
    by_cases hd : j = digit
    · subst j
      simp [hne.symm, Function.update, StackChange.apply]
    simp [hr, hd, Function.update, StackChange.apply]
  simpa only [nextDigit, h] using
    (Program.Executes.edit (input := x) (fun _ => popPush remaining digit true) r)

/-- Visit consecutive unary digits while the counter has a token left.
Starting with a zero digit and n+1 tokens visits 0 through n. -/
def enumerateDigit (remaining digit : Fin k) (body : Program k) : Program k :=
  .loop (nonemptyStack remaining) (.seq body (nextDigit remaining digit))

theorem enumerateDigit_executes (x : Bits) (remaining digit : Fin k) (hne : remaining ≠ digit)
    (body : Program k) (I : ℕ → Registers k → Prop) (bound limit : ℕ)
    (step : ∀ i r, i < limit → I i r →
      ∃ s t, body.Executes x r s t ∧ t ≤ bound ∧
        s.stack remaining = r.stack remaining ∧ s.stack digit = r.stack digit ∧
        I (i + 1) (nextDigitState remaining digit s))
    (i m : ℕ) (hlimit : i + m ≤ limit) (r : Registers k)
    (hrem : r.stack remaining = List.replicate m true)
    (hdig : r.stack digit = List.replicate i true) (hI : I i r) :
    ∃ z t, (enumerateDigit remaining digit body).Executes x r z t ∧
      t ≤ m * (bound + 2) + 1 ∧ z.stack remaining = [] ∧
      z.stack digit = List.replicate (i + m) true ∧ I (i + m) z := by
  induction m generalizing i r with
  | zero =>
    have hrem' : r.stack remaining = [] := by simpa using hrem
    have ht : nonemptyStack remaining (r.view x) = false := by
      simp [nonemptyStack, Registers.view, hrem']
    exact ⟨r, 1, Program.Executes.done ht, by simp, hrem', by simpa using hdig,
      by simpa using hI⟩
  | succ m ih =>
    obtain ⟨s, t, he, hb, hsr, hsd, hsI⟩ := step i r (by omega) hI
    let q := nextDigitState remaining digit s
    have hqr : q.stack remaining = List.replicate m true := by
      simp [q, nextDigitState, hne, hsr, hrem, List.replicate_succ]
    have hqd : q.stack digit = List.replicate (i + 1) true := by
      simp [q, nextDigitState, hsd, hdig, List.replicate_succ]
    obtain ⟨z, u, hz, hu, hzr, hzd, hzI⟩ :=
      ih (i + 1) (by omega) q hqr hqd hsI
    have ht : nonemptyStack remaining (r.view x) = true := by
      simp [nonemptyStack, Registers.view, hrem, List.replicate_succ]
    have hn := Program.Executes.next ht
      (Program.Executes.seq he (nextDigit_executes x remaining digit hne s)) hz
    refine ⟨z, _, hn, ?_, hzr, ?_, ?_⟩
    · rw [Nat.succ_mul]
      omega
    · rwa [show i + (m + 1) = i + 1 + m by omega]
    · rwa [show i + (m + 1) = i + 1 + m by omega]

/-- Copy the fixed bound into a local counter, visit the digits, and reset the digit.
The body and its invariant can be instantiated by an inner digit loop. -/
def visitRange (bound remaining digit scratch : Fin k) (body : Program k) : Program k :=
  .seq (copyStack bound remaining scratch)
    (.seq (enumerateDigit remaining digit body) (clearStack digit))

open private putStack putStack_same putStack_other from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_06_ValidateInput

theorem visitRange_executes (x : Bits) (bound remaining digit scratch : Fin k)
    (hbr : bound ≠ remaining) (hbs : bound ≠ scratch) (hrs : remaining ≠ scratch)
    (hrd : remaining ≠ digit) (body : Program k) (I : ℕ → Registers k → Prop)
    (n cost : ℕ)
    (stableRemaining : ∀ i r bs, I i (putStack r remaining bs) ↔ I i r)
    (stableDigit : ∀ i r bs, I i (putStack r digit bs) ↔ I i r)
    (step : ∀ i r, i < n → I i r → r.stack digit = List.replicate i true →
      ∃ s t, body.Executes x r s t ∧ t ≤ cost ∧ I (i + 1) s ∧
        s.stack remaining = r.stack remaining ∧ s.stack digit = r.stack digit)
    (r : Registers k) (hbound : r.stack bound = List.replicate n true)
    (hrem : r.stack remaining = []) (hdig : r.stack digit = []) (hscr : r.stack scratch = [])
    (hI : I 0 r) :
    ∃ z t, (visitRange bound remaining digit scratch body).Executes x r z t ∧
      t ≤ 4 * n + 2 + (n * (cost + 2) + 1) + (2 * n + 1) ∧
      z.stack remaining = [] ∧ z.stack digit = [] ∧ I n z := by
  let s := putStack r remaining (List.replicate n true)
  have hcopy := copyStack_executes x r bound remaining scratch hbr hbs hrs hscr
  rw [hbound, hrem, List.append_nil, List.length_replicate] at hcopy
  let J (i : ℕ) (a : Registers k) := I i a ∧ a.stack digit = List.replicate i true
  have hstep : ∀ i a, i < n → J i a →
      ∃ b t, body.Executes x a b t ∧ t ≤ cost ∧
        b.stack remaining = a.stack remaining ∧ b.stack digit = a.stack digit ∧
        J (i + 1) (nextDigitState remaining digit b) := by
    intro i a hi ha
    obtain ⟨b, t, hr, hc, hb, hrem, hdigit⟩ := step i a hi ha.1 ha.2
    refine ⟨b, t, hr, hc, hrem, hdigit, ?_, ?_⟩
    · change I (i + 1)
        (putStack (putStack b remaining (b.stack remaining).tail) digit (true :: b.stack digit))
      rwa [stableDigit, stableRemaining]
    · simp [nextDigitState, hdigit, ha.2, List.replicate_succ]
  have hs : s.stack digit = [] := by
    rw [putStack_other _ _ _ _ hrd.symm, hdig]
  have hj : J 0 s := ⟨(stableRemaining _ _ _).2 hI, by simpa using hs⟩
  obtain ⟨a, t, ha, ht, har, had, hai⟩ :=
    enumerateDigit_executes x remaining digit hrd body J cost n hstep 0 n
      (by simp) s (putStack_same _ _ _) (by simpa using hs) hj
  simp only [Nat.zero_add] at had hai
  have hclear := clearStack_executes x a digit
  rw [had, List.length_replicate] at hclear
  refine ⟨putStack a digit [], _, Program.Executes.seq hcopy (Program.Executes.seq ha hclear),
    by omega, ?_, putStack_same _ _ _, (stableDigit _ _ _).2 hai.1⟩
  rwa [putStack_other _ _ _ _ hrd]

end DigitLoop

section BoundedConversion

variable {k : ℕ}

private def hasFuel {k : ℕ} (src fuel : Fin k) (v : View k) : Bool :=
  nonemptyStack src v && nonemptyStack fuel v

/-- Transfer the value of a binary natural to unary, consuming one fuel
token per unit. If fuel runs out, the source contains the unconverted remainder. -/
def toUnary (src scratch fuel dst : Fin k) : Program k :=
  .loop (hasFuel src fuel) (.seq (decrementBits src scratch) (nextDigit fuel dst))

open private putStack putStack_same putStack_other bits_nonempty
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_06_ValidateInput

theorem toUnary_executes (x : Bits) (src scratch fuel dst : Fin k)
    (hss : src ≠ scratch) (hsf : src ≠ fuel) (hsd : src ≠ dst)
    (hfs : fuel ≠ scratch) (hds : dst ≠ scratch) (hfd : fuel ≠ dst)
    (r : Registers k) (n m w : ℕ)
    (hr : r.stack src = n.bits) (hs : r.stack scratch = [])
    (hf : r.stack fuel = List.replicate m true) (hw : n.bits.length ≤ w) :
    ∃ z t, (toUnary src scratch fuel dst).Executes x r z t ∧
      t ≤ min n m * (4 * w + 7) + 1 ∧
      z.stack src = (n - min n m).bits ∧
      z.stack fuel = List.replicate (m - min n m) true ∧
      z.stack dst = List.replicate (min n m) true ++ r.stack dst ∧
      z.stack scratch = [] ∧ z.head = r.head ∧ z.reversed = r.reversed ∧
      ∀ j, j ≠ src → j ≠ fuel → j ≠ dst → z.stack j = r.stack j := by
  induction m generalizing n r with
  | zero =>
    have ht : hasFuel src fuel (r.view x) = false := by
      simp [hasFuel, nonemptyStack, Registers.view, hf]
    exact ⟨r, 1, Program.Executes.done ht, by simp, by simpa using hr,
      by simpa using hf, by simp, hs, rfl, rfl, fun _ _ _ _ => rfl⟩
  | succ m ih =>
    cases n with
    | zero =>
      have ht : hasFuel src fuel (r.view x) = false := by
        simp [hasFuel, nonemptyStack, Registers.view, hr]
      exact ⟨r, 1, Program.Executes.done ht, by simp, by simpa using hr,
        by simpa using hf, by simp, hs, rfl, rfl, fun _ _ _ _ => rfl⟩
    | succ n =>
      let s := putStack r src n.bits
      let u := nextDigitState fuel dst s
      obtain ⟨b, hb, he⟩ := decrementBits_executes x r src scratch hss hs (n + 1)
        (Nat.succ_pos _) hr
      have he' : (decrementBits src scratch).Executes x r s b := by simpa [s] using he
      have hs' : s.stack scratch = [] := (putStack_other _ _ _ _ hss.symm).trans hs
      have hf' : s.stack fuel = List.replicate (m + 1) true :=
        (putStack_other _ _ _ _ hsf.symm).trans hf
      have hu : u.stack src = n.bits := by
        simp [u, nextDigitState, Function.update_of_ne, hsf, hsd, s]
      have hus : u.stack scratch = [] := by
        simp [u, nextDigitState, Function.update_of_ne, hfs.symm, hds.symm, hs']
      have huf : u.stack fuel = List.replicate m true := by
        simp [u, nextDigitState, Function.update_of_ne, hfd, hf', List.replicate_succ]
      have hud : u.stack dst = true :: r.stack dst := by
        simp [u, nextDigitState, s, putStack_other _ _ _ _ hsd.symm]
      have hw' : n.bits.length ≤ w := by
        have h := Nat.size_le_size (Nat.le_succ n)
        simpa only [← Nat.size_eq_bits_len] using h.trans (Nat.size_eq_bits_len _ ▸ hw)
      obtain ⟨z, t, hz, ht, hzr, hzf, hzd, hzs, hhead, hout, hkeep⟩ := ih u n hu hus huf hw'
      have htest : hasFuel src fuel (r.view x) = true := by
        simp [hasFuel, nonemptyStack, Registers.view, hr, hf, List.replicate_succ,
          bits_nonempty _ (Nat.succ_pos _)]
      have hm : min (n + 1) (m + 1) = min n m + 1 := by omega
      have hc : 1 + (b + 1) ≤ 4 * w + 7 := by omega
      refine ⟨z, _, Program.Executes.next htest
        (Program.Executes.seq he' (nextDigit_executes x fuel dst hfd s)) hz,
        ?_, ?_, ?_, ?_, hzs, hhead, hout, ?_⟩
      · rw [hm, Nat.succ_mul]
        omega
      · simpa only [hm, Nat.add_sub_add_right] using hzr
      · simpa only [hm, Nat.add_sub_add_right] using hzf
      · rw [hm, List.replicate_add, List.append_assoc, hzd, hud]
        rfl
      · intro j hj₁ hj₂ hj₃
        rw [hkeep j hj₁ hj₂ hj₃]
        simp [u, nextDigitState, s, Function.update_of_ne, putStack_other _ _ _ _ hj₁, hj₂, hj₃]

end BoundedConversion
section OccurrenceSlots

variable {k : ℕ}

abbrev indexCode := Specs.JointGeometry.DenseReadWord.indexCode
abbrev storedIndices {k : ℕ} (r : Registers k) :=
  Specs.JointGeometry.DenseReadWord.storedIndices r

open private putStack putStack_same putStack_other recordFlag recordFlag_executes
  idle idle_executes from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_06_ValidateInput

def insertIndex (src scratch flag : Fin k) : List (Fin k) → Program k
  | [] => recordFlag flag (fun _ => false)
  | i :: rest =>
    .branch (nonemptyStack i) (insertIndex src scratch flag rest)
      (.seq (copyStack src i scratch) (recordFlag i (fun _ => true)))

theorem storedIndices_nil {r : Registers k} {slots : List (Fin k)}
    (h : ∀ j ∈ slots, r.stack j = []) : storedIndices r slots [] := by
  refine ⟨by simp, ?_⟩
  simp only [List.length_nil, Nat.sub_zero, List.map_nil, List.nil_append]
  induction slots with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons, List.length_cons, List.replicate_succ, h p List.mem_cons_self,
      ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]

theorem map_stack_eq_of_eqOn {r s : Registers k} {slots : List (Fin k)}
    (h : ∀ j ∈ slots, s.stack j = r.stack j) : slots.map s.stack = slots.map r.stack :=
  List.map_congr_left h

theorem insertIndex_executes (x : Bits) (src scratch flag : Fin k)
    (slots : List (Fin k)) (hslots : slots.Nodup) (hsrc : src ∉ slots)
    (hscr : scratch ∉ slots) (hflag : flag ∉ slots) (hss : src ≠ scratch)
    (r : Registers k) (i : ℕ) (is : List ℕ)
    (hr : r.stack src = List.replicate i true) (hs : r.stack scratch = [])
    (h : storedIndices r slots is) :
    ∃ z t, (insertIndex src scratch flag slots).Executes x r z t ∧
      t ≤ slots.length + 4 * i + 4 ∧
      (if is.length < slots.length then storedIndices z slots (is ++ [i]) ∧ z.stack flag = r.stack flag
       else storedIndices z slots is ∧ z.stack flag = false :: r.stack flag) ∧
      z.head = r.head ∧ z.reversed = r.reversed ∧
      ∀ j, j ∉ slots → j ≠ flag → z.stack j = r.stack j := by
  induction slots generalizing r is with
  | nil =>
    have his : is = [] := List.eq_nil_of_length_eq_zero (by simpa using h.1)
    subst is
    refine ⟨putStack r flag (false :: r.stack flag), 1,
      recordFlag_executes x flag (fun _ => false) r, by simp, ?_, rfl, rfl, ?_⟩
    · simp [storedIndices, DenseReadWord.storedIndices]
    · intro j _ hj
      exact putStack_other _ _ _ _ hj
  | cons p ps ih =>
    have hnp := (List.nodup_cons.mp hslots).1
    have hnd := (List.nodup_cons.mp hslots).2
    have hsp : src ≠ p := fun he => hsrc (by simp [he])
    have hscp : p ≠ scratch := fun he => hscr (by simp [he])
    have hpfl : p ≠ flag := fun he => hflag (by simp [he])
    cases is with
    | nil =>
      have hrep : r.stack p = [] ∧ ps.map r.stack = List.replicate ps.length [] := by
        simpa [List.replicate_succ] using h.2
      have htest : nonemptyStack p (r.view x) = false := by
        simp [nonemptyStack, Registers.view, hrep.1]
      let s := putStack r p (List.replicate i true)
      let z := putStack s p (indexCode i)
      have hc := copyStack_executes x r src p scratch hsp hss hscp hs
      rw [hr, hrep.1, List.append_nil, List.length_replicate] at hc
      have hmark : (recordFlag p (fun _ => true)).Executes x s z 1 := by
        have he := recordFlag_executes x p (fun _ => true) s
        rw [show s.stack p = List.replicate i true from putStack_same _ _ _] at he
        exact he
      have hframe : ∀ j, j ≠ p → z.stack j = r.stack j := by
        intro j hj
        exact (putStack_other _ _ _ _ hj).trans (putStack_other _ _ _ _ hj)
      refine ⟨z, _, Program.Executes.no htest (Program.Executes.seq hc hmark),
        by simp; omega, ?_, rfl, rfl, fun j hj _ => hframe j (fun h => hj (by simp [h]))⟩
      simp only [List.length_nil, List.length_cons, Nat.zero_lt_succ, ite_eq_left, List.nil_append]
      refine ⟨⟨by simp, ?_⟩, hframe _ hpfl.symm⟩
      rw [List.map_cons, show z.stack p = indexCode i from putStack_same _ _ _,
        map_stack_eq_of_eqOn (fun j hj => hframe j (fun he => hnp (he ▸ hj))), hrep.2]
      simp
    | cons a as =>
      have hrep : r.stack p = indexCode a ∧ storedIndices r ps as := by
        have hc : r.stack p = indexCode a ∧
            ps.map r.stack = as.map indexCode ++ List.replicate (ps.length - as.length) [] := by
          simpa only [List.map_cons, List.length_cons, List.cons_append, Nat.add_sub_add_right,
            List.cons.injEq] using h.2
        exact ⟨hc.1, by simpa only [List.length_cons, Nat.succ_le_succ_iff] using h.1, hc.2⟩
      have htest : nonemptyStack p (r.view x) = true := by
        simp [nonemptyStack, Registers.view, hrep.1, indexCode, DenseReadWord.indexCode, List.replicate_succ]
      obtain ⟨z, t, hz, ht, hp, hh, ho, hkeep⟩ := ih hnd
        (fun hj => hsrc (List.mem_cons_of_mem _ hj)) (fun hj => hscr (List.mem_cons_of_mem _ hj))
        (fun hj => hflag (List.mem_cons_of_mem _ hj)) r as hr hs hrep.2
      have hzp : z.stack p = indexCode a := (hkeep _ hnp hpfl).trans hrep.1
      have hcons (ls : List ℕ) (hls : storedIndices z ps ls) : storedIndices z (p :: ps) (a :: ls) := by
        exact ⟨by simpa only [List.length_cons, Nat.succ_le_succ_iff] using hls.1,
          by simpa only [List.map_cons, List.length_cons, List.cons_append, Nat.add_sub_add_right,
            hzp, List.cons.injEq, true_and] using hls.2⟩
      refine ⟨z, 1 + t, Program.Executes.yes htest hz, by simp; omega, ?_, hh, ho, ?_⟩
      · simp only [List.length_cons, Nat.succ_lt_succ_iff]
        by_cases hb : as.length < ps.length
        · simp only [hb, ite_true] at hp ⊢
          exact ⟨hcons _ hp.1, hp.2⟩
        · simp only [hb, ite_false] at hp ⊢
          exact ⟨hcons _ hp.1, hp.2⟩
      · intro j hj hjf
        exact hkeep j (fun hm => hj (List.mem_cons_of_mem _ hm)) hjf


/-- Expand one parsed exponent into repeated stored occurrences. -/
def insertCopies (src scratch flag : Fin k) (slots : List (Fin k)) : ℕ → Program k
  | 0 => idle
  | e + 1 => .seq (insertIndex src scratch flag slots)
    (.branch (matchFlag flag) (insertCopies src scratch flag slots e) idle)

theorem insertCopies_executes (x : Bits) (src scratch flag : Fin k)
    (slots : List (Fin k)) (hslots : slots.Nodup) (hsrc : src ∉ slots)
    (hscr : scratch ∉ slots) (hflag : flag ∉ slots) (hss : src ≠ scratch)
    (hsf : src ≠ flag) (hscf : scratch ≠ flag)
    (r : Registers k) (i e : ℕ) (is : List ℕ)
    (hr : r.stack src = List.replicate i true) (hs : r.stack scratch = [])
    (hf : matchFlag flag (r.view x) = true) (h : storedIndices r slots is) :
    ∃ z t, (insertCopies src scratch flag slots e).Executes x r z t ∧
      t ≤ e * (slots.length + 4 * i + 6) + 1 ∧
      matchFlag flag (z.view x) = decide (is.length + e ≤ slots.length) ∧
      (is.length + e ≤ slots.length → storedIndices z slots (is ++ List.replicate e i)) ∧
      z.head = r.head ∧ z.reversed = r.reversed ∧
      ∀ j, j ∉ slots → j ≠ flag → z.stack j = r.stack j := by
  induction e generalizing r is with
  | zero =>
    exact ⟨r, 1, idle_executes x r, by simp, by simp [hf, h.1],
      fun _ => by simpa using h, rfl, rfl, fun _ _ _ => rfl⟩
  | succ e ih =>
    obtain ⟨s, t, he, ht, hm, hh, ho, hkeep⟩ :=
      insertIndex_executes x src scratch flag slots hslots hsrc hscr hflag hss r i is hr hs h
    by_cases hfitting : is.length < slots.length
    · simp only [hfitting, ite_true] at hm
      have hsflag : matchFlag flag (s.view x) = true := by
        simpa [matchFlag, Registers.view, hm.2] using hf
      obtain ⟨z, u, hz, hu, hzf, hzstored, hzh, hzo, hzk⟩ :=
        ih s (is ++ [i]) ((hkeep _ hsrc hsf).trans hr) ((hkeep _ hscr hscf).trans hs)
          hsflag hm.1
      have hlen : (is ++ [i]).length + e = is.length + (e + 1) := by simp; omega
      rw [hlen] at hzf hzstored
      refine ⟨z, _, Program.Executes.seq he (Program.Executes.yes hsflag hz),
        ?_, hzf, ?_, hzh.trans hh, hzo.trans ho, ?_⟩
      · rw [Nat.succ_mul]
        omega
      · intro hfit
        simpa [List.replicate_succ, List.append_assoc] using hzstored hfit
      · intro j hj hjf
        exact (hzk _ hj hjf).trans (hkeep _ hj hjf)
    · simp only [hfitting, ite_false] at hm
      have hsflag : matchFlag flag (s.view x) = false := by simp [matchFlag, Registers.view, hm.2]
      have hnfit : ¬ is.length + (e + 1) ≤ slots.length := by omega
      refine ⟨s, _, Program.Executes.seq he (Program.Executes.no hsflag (idle_executes x s)),
        ?_, by simp [hsflag, hnfit], fun hn => (hnfit hn).elim, hh, ho, hkeep⟩
      rw [Nat.succ_mul]
      omega

end OccurrenceSlots
section ReadUnary

variable {k : ℕ}

open private putStack putStack_same putStack_other recordFlag recordFlag_executes
  bits_nonempty from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_06_ValidateInput

/-- Read one canonical natural, with the same bound as the available unary fuel. -/
def readBoundedNat (m : ℕ) : Parser ℕ := fun input => do
  let (i, rest) ← readNat input
  if i ≤ m then some (i, rest) else none

private def noBinaryRemainder (src : Fin k) (v : View k) : Bool :=
  !(nonemptyStack src v)

/-- Slots are scratch, payload, success flag, unary bound, fuel, and result. -/
def scanUnaryNat (slots : Fin 6 → Fin k) : Program k :=
  .seq (scanNatBits (slots 0) (slots 1) (slots 2))
    (.branch (matchFlag (slots 2))
      (.seq (copyStack (slots 3) (slots 4) (slots 0))
        (.seq (toUnary (slots 1) (slots 0) (slots 4) (slots 5))
          (.seq (recordFlag (slots 2) (noBinaryRemainder (slots 1)))
            (.seq (clearStack (slots 1)) (clearStack (slots 4))))))
      (clearStack (slots 1)))

theorem scanUnaryNat_executes (slots : Fin 6 → Fin k) (hinj : Function.Injective slots)
    (pre suffix : Bits) (r : Registers k) (hh : r.head = pre.length)
    (m : ℕ) (hbound : r.stack (slots 3) = List.replicate m true)
    (h0 : r.stack (slots 0) = []) (h1 : r.stack (slots 1) = [])
    (h4 : r.stack (slots 4) = []) :
    ∃ z t, (scanUnaryNat slots).Executes (pre ++ suffix) r z t ∧
      t ≤ 6 * suffix.length + 20 + m * (4 * suffix.length + 13) ∧
      matchFlag (slots 2) (z.view (pre ++ suffix)) = (readBoundedNat m suffix).isSome ∧
      z.stack (slots 0) = [] ∧ z.stack (slots 1) = [] ∧ z.stack (slots 4) = [] ∧
      z.reversed = r.reversed ∧
      (∀ j, j ≠ slots 1 → j ≠ slots 2 → j ≠ slots 4 → j ≠ slots 5 → z.stack j = r.stack j) ∧
      ∀ i tail, readBoundedNat m suffix = some (i, tail) →
        z.stack (slots 5) = List.replicate i true ++ r.stack (slots 5) ∧
        z.head = r.head + (encodeNat i).length := by
  let x := pre ++ suffix
  have hn {i j : Fin 6} (h : i ≠ j) : slots i ≠ slots j := hinj.ne h
  obtain ⟨s, t, he, ht, hs0, hs2, hswidth, hso, hsk, hsval⟩ :=
    scanNatBits_executes (slots 0) (slots 1) (slots 2)
      (hn (by decide)) (hn (by decide)) (hn (by decide)) suffix pre r hh h0 h1
  have hs4 := (hsk (slots 4) (hn (by decide)) (hn (by decide)) (hn (by decide))).trans h4
  have htest : matchFlag (slots 2) (s.view x) = (readNat suffix).isSome := by
    cases h : (readNat suffix).isSome <;> simp [matchFlag, Registers.view, hs2, h]
  cases hread : readNat suffix with
  | none =>
    have hf : matchFlag (slots 2) (s.view x) = false := by simpa [hread] using htest
    let z := putStack s (slots 1) []
    have hc := clearStack_executes x s (slots 1)
    have hcval (j) (hj : j ≠ slots 1) : z.stack j = s.stack j := putStack_other _ _ _ _ hj
    have hflag : matchFlag (slots 2) (z.view x) = false := by
      simpa only [matchFlag, Registers.view, hcval (slots 2) (hn (by decide))] using hf
    refine ⟨z, _, Program.Executes.seq he (Program.Executes.no hf hc), ?_,
      by simpa [readBoundedNat, hread] using hflag,
      (hcval _ (hn (by decide))).trans hs0, putStack_same _ _ _,
      (hcval _ (hn (by decide))).trans hs4, hso, ?_, ?_⟩
    · have hnonneg : 0 ≤ m * (4 * suffix.length + 13) := Nat.zero_le _
      omega
    · intro j hj1 hj2 _ _
      rw [hcval _ hj1]
      by_cases hj0 : j = slots 0
      · subst j
        exact hs0.trans h0.symm
      exact hsk j hj0 hj1 hj2
    · simp [readBoundedNat, hread]
  | some item =>
    obtain ⟨i, tail⟩ := item
    obtain ⟨hbits, hhead⟩ := hsval i tail hread
    have hf : matchFlag (slots 2) (s.view x) = true := by simpa [hread] using htest
    have hs3 := (hsk (slots 3) (hn (by decide)) (hn (by decide)) (hn (by decide))).trans hbound
    let q := putStack s (slots 4) (List.replicate m true)
    have hcopy := copyStack_executes x s (slots 3) (slots 4) (slots 0)
      (hn (by decide)) (hn (by decide)) (hn (by decide)) hs0
    rw [hs3, hs4, List.append_nil, List.length_replicate] at hcopy
    have hq1 : q.stack (slots 1) = i.bits :=
      (putStack_other _ _ _ _ (hn (by decide))).trans hbits
    have hq0 : q.stack (slots 0) = [] := (putStack_other _ _ _ _ (hn (by decide))).trans hs0
    obtain ⟨a, v, hva, hv, ha1, ha4, ha5, ha0, hah, hao, hak⟩ :=
      toUnary_executes x (slots 1) (slots 0) (slots 4) (slots 5)
        (hn (by decide)) (hn (by decide)) (hn (by decide)) (hn (by decide))
        (hn (by decide)) (hn (by decide)) q i m suffix.length hq1 hq0
        (putStack_same _ _ _) (by simpa [hbits] using hswidth)
    have hv' : v ≤ m * (4 * suffix.length + 7) + 1 :=
      hv.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.min_le_right _ _)) _)
    have hjudge : noBinaryRemainder (slots 1) (a.view x) = decide (i ≤ m) := by
      by_cases h : i ≤ m
      · have ha1' : a.stack (slots 1) = [] := by simpa [min_eq_left h] using ha1
        simp [noBinaryRemainder, nonemptyStack, Registers.view, ha1', h]
      · have hp : 0 < i - min i m := by omega
        simp [noBinaryRemainder, nonemptyStack, Registers.view, ha1, bits_nonempty _ hp, h]
    let b := putStack a (slots 2) (decide (i ≤ m) :: a.stack (slots 2))
    let c := putStack b (slots 1) []
    let z := putStack c (slots 4) []
    have hj := recordFlag_executes x (slots 2) (noBinaryRemainder (slots 1)) a
    rw [hjudge] at hj
    have hc := clearStack_executes x b (slots 1)
    have hz := clearStack_executes x c (slots 4)
    have hb1 : b.stack (slots 1) = (i - min i m).bits :=
      (putStack_other _ _ _ _ (hn (by decide))).trans ha1
    have hc4 : c.stack (slots 4) = List.replicate (m - min i m) true :=
      (putStack_other _ _ _ _ (hn (by decide))).trans
        ((putStack_other _ _ _ _ (hn (by decide))).trans ha4)
    have hwidth : (b.stack (slots 1)).length ≤ suffix.length := by
      rw [hb1, Nat.size_eq_bits_len]
      have h := Nat.size_le_size (Nat.sub_le i (min i m))
      exact h.trans (by simpa [hbits, Nat.size_eq_bits_len] using hswidth)
    have hcwidth : (c.stack (slots 4)).length ≤ m := by simp [hc4]
    have hzkeep (j) (hj2 : j ≠ slots 2) (hj1 : j ≠ slots 1) (hj4 : j ≠ slots 4) :
        z.stack j = a.stack j :=
      (putStack_other _ _ _ _ hj4).trans ((putStack_other _ _ _ _ hj1).trans
        (putStack_other _ _ _ _ hj2))
    have hz2 : z.stack (slots 2) = decide (i ≤ m) :: a.stack (slots 2) :=
      (putStack_other _ _ _ _ (hn (by decide))).trans ((putStack_other _ _ _ _ (hn (by decide))).trans
        (putStack_same _ _ _))
    have hflag : matchFlag (slots 2) (z.view x) = (readBoundedNat m suffix).isSome := by
      by_cases h : i ≤ m <;> simp [matchFlag, Registers.view, hz2, readBoundedNat, hread, h]
    refine ⟨z, _, Program.Executes.seq he
      (Program.Executes.yes hf (Program.Executes.seq hcopy
        (Program.Executes.seq hva (Program.Executes.seq hj (Program.Executes.seq hc hz))))),
      ?_, hflag, (hzkeep _ (hn (by decide)) (hn (by decide)) (hn (by decide))).trans ha0,
      (putStack_other _ _ _ _ (hn (by decide))).trans (putStack_same _ _ _),
      putStack_same _ _ _, hao.trans hso, ?_, ?_⟩
    · rw [Nat.mul_add m _ 13, Nat.mul_add m _ 7] at *
      omega
    · intro j hj1 hj2 hj4 hj5
      rw [hzkeep _ hj2 hj1 hj4, hak j hj1 hj4 hj5, putStack_other _ _ _ _ hj4]
      by_cases hj0 : j = slots 0
      · subst j
        exact hs0.trans h0.symm
      exact hsk _ hj0 hj1 hj2
    · intro j rest hj'
      by_cases h : i ≤ m
      · simp [readBoundedNat, hread, h] at hj'
        obtain ⟨rfl, rfl⟩ := hj'
        rw [hzkeep _ (hn (by decide)) (hn (by decide)) (hn (by decide)), ha5, min_eq_left h]
        have hq5 : q.stack (slots 5) = r.stack (slots 5) :=
          (putStack_other _ _ _ _ (hn (by decide))).trans
            (hsk _ (hn (by decide)) (hn (by decide)) (hn (by decide)))
        exact ⟨by rw [hq5], hah.trans hhead⟩
      · simp [readBoundedNat, hread, h] at hj'

end ReadUnary
section ExponentStorage

variable {k : ℕ}

open private putStack putStack_same putStack_other recordFlag recordFlag_executes
  idle idle_executes from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_06_ValidateInput

def readExponentInBank (cap used width : ℕ) : Parser ℕ := fun input => do
  let (e, tail) ← readNat input
  if e ≤ cap ∧ used + e ≤ width then some (e, tail) else none

/-- Read an exponent and append the required copies of the current index.
An exponent outside the fixed cap or available bank space sets failure. -/
def storeExponent (src scratch payload flag : Fin k) (bank : List (Fin k)) (cap : ℕ) : Program k :=
  .seq (scanNatBits scratch payload flag)
    (.branch (matchFlag flag)
      (dispatchExponent payload cap (insertCopies src scratch flag bank)
        (recordFlag flag (fun _ => false)))
      idle)

theorem storeExponent_executes (slots : Fin 4 → Fin k) (hinj : Function.Injective slots)
    (bank : List (Fin k)) (hbank : bank.Nodup) (hdis : ∀ j, slots j ∉ bank)
    (cap : ℕ) (pre suffix : Bits) (r : Registers k) (hh : r.head = pre.length)
    (i : ℕ) (is : List ℕ) (hi : r.stack (slots 0) = List.replicate i true)
    (hs : r.stack (slots 1) = []) (hp : r.stack (slots 2) = [])
    (hbankrep : storedIndices r bank is) :
    ∃ z t, (storeExponent (slots 0) (slots 1) (slots 2) (slots 3) bank cap).Executes
        (pre ++ suffix) r z t ∧
      t ≤ 4 * suffix.length + 13 + 3 * cap.size + cap * (bank.length + 4 * i + 6) ∧
      matchFlag (slots 3) (z.view (pre ++ suffix)) =
        (readExponentInBank cap is.length bank.length suffix).isSome ∧
      z.stack (slots 1) = [] ∧ z.reversed = r.reversed ∧
      (∀ j, j ∉ bank → j ≠ slots 2 → j ≠ slots 3 → z.stack j = r.stack j) ∧
      ∀ e tail, readExponentInBank cap is.length bank.length suffix = some (e, tail) →
        z.stack (slots 2) = [] ∧ storedIndices z bank (is ++ List.replicate e i) ∧
          z.head = r.head + (encodeNat e).length := by
  let x := pre ++ suffix
  have hn {i j : Fin 4} (h : i ≠ j) : slots i ≠ slots j := hinj.ne h
  obtain ⟨s, t, he, ht, hsS, hsflag, hswidth, hso, hkeep, hsval⟩ :=
    scanNatBits_executes (slots 1) (slots 2) (slots 3) (hn (by decide)) (hn (by decide))
      (hn (by decide)) suffix pre r hh hs hp
  have hsF : matchFlag (slots 3) (s.view x) = (readNat suffix).isSome := by
    cases h : (readNat suffix).isSome <;> simp [matchFlag, Registers.view, hsflag, h]
  have keep (j) (hj2 : j ≠ slots 2) (hj3 : j ≠ slots 3) : s.stack j = r.stack j := by
    by_cases h : j = slots 1
    · subst j
      exact hsS.trans hs.symm
    · exact hkeep _ h hj2 hj3
  cases hnread : readNat suffix with
  | none =>
    have hf : matchFlag (slots 3) (s.view x) = false := by simpa [hnread] using hsF
    refine ⟨s, _, Program.Executes.seq he (Program.Executes.no hf (idle_executes x s)),
      by omega, by simpa [readExponentInBank, hnread] using hf, hsS, hso,
      fun j _ hj2 hj3 => keep j hj2 hj3, ?_⟩
    simp [readExponentInBank, hnread]
  | some pr =>
    obtain ⟨e, tail⟩ := pr
    have hf : matchFlag (slots 3) (s.view x) = true := by simpa [hnread] using hsF
    obtain ⟨hse, hsh⟩ := hsval e tail hnread
    let q := putStack s (slots 2) (e.bits.drop cap.size)
    by_cases hcap : e ≤ cap
    · have hsize : e.bits.length ≤ cap.size := by rw [Nat.size_eq_bits_len]; exact Nat.size_le_size hcap
      have hq2 : q.stack (slots 2) = [] := by
        rw [putStack_same]
        exact List.drop_eq_nil_of_le hsize
      have hqS : q.stack (slots 1) = [] := (putStack_other _ _ _ _ (hn (by decide))).trans hsS
      have hqF : matchFlag (slots 3) (q.view x) = true := by
        simpa only [matchFlag, Registers.view, show q.stack (slots 3) = s.stack (slots 3) from
          putStack_other _ _ _ _ (hn (by decide))] using hf
      have hqbank : storedIndices q bank is := by
        refine ⟨hbankrep.1, ?_⟩
        rw [map_stack_eq_of_eqOn (fun j hj =>
          have hj2 : j ≠ slots 2 := fun h => hdis 2 (h ▸ hj)
          have hj3 : j ≠ slots 3 := fun h => hdis 3 (h ▸ hj)
          (putStack_other _ _ _ _ hj2).trans (keep _ hj2 hj3))]
        exact hbankrep.2
      have hqi : q.stack (slots 0) = List.replicate i true :=
        (putStack_other _ _ _ _ (hn (by decide))).trans
          ((keep _ (hn (by decide)) (hn (by decide))).trans hi)
      obtain ⟨z, u, hz, hu, hzf, hstored, hzh, hzo, hzk⟩ :=
        insertCopies_executes x (slots 0) (slots 1) (slots 3) bank hbank (hdis 0) (hdis 1) (hdis 3)
          (hn (by decide)) (hn (by decide)) (hn (by decide)) q i e is hqi hqS hqF hqbank
      have hu' := hu.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hcap) 1)
      have hd := dispatchExponent_executes (slots 2) cap e (insertCopies (slots 0) (slots 1) (slots 3) bank)
        (recordFlag (slots 3) (fun _ => false)) x s z u hse (by simpa [hcap] using hz)
      refine ⟨z, _, Program.Executes.seq he (Program.Executes.yes hf hd), ?_, ?_,
        (hzk _ (hdis 1) (hn (by decide))).trans hqS, hzo.trans hso, ?_, ?_⟩
      · have hmn : min cap.size e.bits.length ≤ cap.size := Nat.min_le_left _ _
        omega
      · change matchFlag (slots 3) (z.view x) = _
        rw [hzf]
        by_cases h : is.length + e ≤ bank.length <;> simp [readExponentInBank, hnread, hcap, h]
      · intro j hj hj2 hj3
        exact (hzk _ hj hj3).trans ((putStack_other _ _ _ _ hj2).trans (keep _ hj2 hj3))
      · intro f tail' h
        by_cases hc : is.length + e ≤ bank.length
        · have heq : e = f ∧ tail = tail' := by
            simpa [readExponentInBank, hnread, hcap, hc] using h
          obtain ⟨rfl, rfl⟩ := heq
          exact ⟨(hzk _ (hdis 2) (hn (by decide))).trans hq2, hstored hc, hzh.trans hsh⟩
        · simp [readExponentInBank, hnread, hcap, hc] at h
    · let z := putStack q (slots 3) (false :: q.stack (slots 3))
      have hrej : (recordFlag (slots 3) (fun _ => false)).Executes x q z 1 :=
        recordFlag_executes x (slots 3) (fun _ => false) q
      have hd := dispatchExponent_executes (slots 2) cap e (insertCopies (slots 0) (slots 1) (slots 3) bank)
        (recordFlag (slots 3) (fun _ => false)) x s z 1 hse (by simpa [hcap] using hrej)
      have hmn : min cap.size e.bits.length ≤ cap.size := Nat.min_le_left _ _
      refine ⟨z, _, Program.Executes.seq he (Program.Executes.yes hf hd), by omega,
        by simp [z, matchFlag, Registers.view, readExponentInBank, hnread, hcap],
        ?_, hso, ?_, by simp [readExponentInBank, hnread, hcap]⟩
      · exact (putStack_other _ _ _ _ (hn (by decide))).trans
          ((putStack_other _ _ _ _ (hn (by decide))).trans hsS)
      · intro j _ hj2 hj3
        exact (putStack_other _ _ _ _ hj3).trans ((putStack_other _ _ _ _ hj2).trans
          (keep _ hj2 hj3))

end ExponentStorage

section RecordStorage

variable {k : ℕ}

open private putStack putStack_same putStack_other nat_read_inverse idle idle_executes
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_06_ValidateInput

def readStoredRecord (n cap used width : ℕ) : Parser (ℕ × ℕ) := fun input => do
  let (i, rest) ← readBoundedNat n input
  let (e, tail) ← readExponentInBank cap used width rest
  pure ((i, e), tail)

private theorem readBoundedNat_some {n i : ℕ} {input rest : Bits}
    (h : readBoundedNat n input = some (i, rest)) :
    i ≤ n ∧ input = encodeNat i ++ rest := by
  cases hread : readNat input with
  | none => simp [readBoundedNat, hread] at h
  | some p =>
    obtain ⟨b, rest'⟩ := p
    by_cases hb : b ≤ n
    · simp [readBoundedNat, hread, hb] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hb, nat_read_inverse _ _ _ hread⟩
    · simp [readBoundedNat, hread, hb] at h

private theorem readExponentInBank_some {cap used width e : ℕ} {input rest : Bits}
    (h : readExponentInBank cap used width input = some (e, rest)) :
    input = encodeNat e ++ rest := by
  cases hread : readNat input with
  | none => simp [readExponentInBank, hread] at h
  | some p =>
    obtain ⟨b, rest'⟩ := p
    by_cases hb : b ≤ cap ∧ used + b ≤ width
    · simp [readExponentInBank, hread, hb] at h
      obtain ⟨rfl, rfl⟩ := h
      exact nat_read_inverse _ _ _ hread
    · simp [readExponentInBank, hread, hb] at h

private def exponentSlots (slots : Fin 6 → Fin k) : Fin 4 → Fin k :=
  ![slots 5, slots 0, slots 1, slots 2]

private theorem exponentSlots_injective {slots : Fin 6 → Fin k} (h : Function.Injective slots) :
    Function.Injective (exponentSlots slots) := by
  have he : Function.Injective (![5, 0, 1, 2] : Fin 4 → Fin 6) := by decide
  have hm : exponentSlots slots = slots ∘ (![5, 0, 1, 2] : Fin 4 → Fin 6) := by
    funext j
    fin_cases j <;> rfl
  rw [hm]
  exact h.comp he

/-- Read an index and its exponent, expanding the multiplicity in the bank.
A failure stops the surrounding count before it uses any temporary stack. -/
def storeRecord (slots : Fin 6 → Fin k) (bank : List (Fin k)) (cap : ℕ) : Program k :=
  .seq (scanUnaryNat slots)
    (.branch (matchFlag (slots 2))
      (.seq (storeExponent (slots 5) (slots 0) (slots 1) (slots 2) bank cap)
        (clearStack (slots 5))) idle)

def recordCost (cap width n L : ℕ) : ℕ :=
  10 * L + 36 + n * (4 * L + 15) + 3 * cap.size + cap * (width + 4 * n + 6)

theorem storeRecord_executes (slots : Fin 6 → Fin k) (hinj : Function.Injective slots)
    (bank : List (Fin k)) (hbank : bank.Nodup) (hdis : ∀ j, slots j ∉ bank)
    (cap : ℕ) (pre suffix : Bits) (r : Registers k) (hh : r.head = pre.length)
    (n : ℕ) (hbound : r.stack (slots 3) = List.replicate n true)
    (h0 : r.stack (slots 0) = []) (h1 : r.stack (slots 1) = [])
    (h4 : r.stack (slots 4) = []) (h5 : r.stack (slots 5) = [])
    (is : List ℕ) (hbankrep : storedIndices r bank is) :
    ∃ z t, (storeRecord slots bank cap).Executes (pre ++ suffix) r z t ∧
      t ≤ recordCost cap bank.length n suffix.length ∧
      matchFlag (slots 2) (z.view (pre ++ suffix)) =
        (readStoredRecord n cap is.length bank.length suffix).isSome ∧
      z.stack (slots 0) = [] ∧ z.stack (slots 4) = [] ∧ z.reversed = r.reversed ∧
      (∀ j, j ∉ bank → j ≠ slots 1 → j ≠ slots 2 → j ≠ slots 5 → z.stack j = r.stack j) ∧
      ∀ p tail, readStoredRecord n cap is.length bank.length suffix = some (p, tail) →
        suffix = (encodeNat p.1 ++ encodeNat p.2) ++ tail ∧
        z.stack (slots 1) = [] ∧ z.stack (slots 5) = [] ∧
        storedIndices z bank (is ++ List.replicate p.2 p.1) ∧
        z.head = r.head + (encodeNat p.1).length + (encodeNat p.2).length := by
  let x := pre ++ suffix
  have hn {a b : Fin 6} (h : a ≠ b) : slots a ≠ slots b := hinj.ne h
  obtain ⟨s, t, he, ht, hf, hs0, hs1, hs4, hso, hk, hsval⟩ :=
    scanUnaryNat_executes slots hinj pre suffix r hh n hbound h0 h1 h4
  have hkeepS (j) (hj1 : j ≠ slots 1) (hj2 : j ≠ slots 2) (hj5 : j ≠ slots 5) :
      s.stack j = r.stack j := by
    by_cases h : j = slots 4
    · subst j
      exact hs4.trans h4.symm
    · exact hk j hj1 hj2 h hj5
  cases hparse : readBoundedNat n suffix with
  | none =>
    have hflag : matchFlag (slots 2) (s.view x) = false := by simpa [hparse] using hf
    refine ⟨s, _, Program.Executes.seq he (Program.Executes.no hflag (idle_executes x s)),
      ?_, by simpa [readStoredRecord, hparse] using hflag, hs0, hs4, hso,
      fun j _ => hkeepS j, by simp [readStoredRecord, hparse]⟩
    unfold recordCost
    rw [Nat.mul_add n _ 15, Nat.mul_add n _ 13] at *
    omega
  | some pr =>
    obtain ⟨i, rest⟩ := pr
    obtain ⟨hi, hsplit⟩ := readBoundedNat_some hparse
    have hpart := hsval i rest hparse
    have hhead : s.head = (pre ++ encodeNat i).length := by
      rw [hpart.2, hh, List.length_append, Nat.cast_add]
    have hx : x = (pre ++ encodeNat i) ++ rest := by simp [x, hsplit, List.append_assoc]
    have hdis' : ∀ j, exponentSlots slots j ∉ bank := by
      intro j
      fin_cases j <;> exact hdis _
    have hbankS : storedIndices s bank is := by
      refine ⟨hbankrep.1, ?_⟩
      rw [map_stack_eq_of_eqOn (fun j hj =>
        hkeepS j (fun h => hdis 1 (h ▸ hj)) (fun h => hdis 2 (h ▸ hj))
          (fun h => hdis 5 (h ▸ hj)))]
      exact hbankrep.2
    have hsi : s.stack (slots 5) = List.replicate i true := by simpa [h5] using hpart.1
    obtain ⟨q, u, hu, hut, hqf, hq0, hqo, hqkeep, hqval⟩ :=
      storeExponent_executes (exponentSlots slots) (exponentSlots_injective hinj) bank hbank
        hdis' cap (pre ++ encodeNat i) rest s hhead i is hsi hs0 hs1 hbankS
    change (storeExponent (slots 5) (slots 0) (slots 1) (slots 2) bank cap).Executes _ s q u at hu
    rw [← hx] at hu hqf
    have hq5 : q.stack (slots 5) = List.replicate i true :=
      (hqkeep (slots 5) (hdis 5) (hn (by decide)) (hn (by decide))).trans hsi
    have htest : matchFlag (slots 2) (s.view x) = true := by simpa [hparse] using hf
    let z := putStack q (slots 5) []
    have hzc (j) (hj : j ≠ slots 5) : z.stack j = q.stack j := putStack_other _ _ _ _ hj
    have hclear := clearStack_executes x q (slots 5)
    rw [hq5, List.length_replicate] at hclear
    have hrest : rest.length ≤ suffix.length := by rw [hsplit, List.length_append]; omega
    have hub : cap * (bank.length + 4 * i + 6) ≤ cap * (bank.length + 4 * n + 6) :=
      Nat.mul_le_mul_left _ (by omega)
    refine ⟨z, _, Program.Executes.seq he (Program.Executes.yes htest
      (Program.Executes.seq hu hclear)), ?_, ?_,
      (hzc _ (hn (by decide))).trans hq0, ?_, hqo.trans hso, ?_, ?_⟩
    · unfold recordCost
      rw [Nat.mul_add n _ 15, Nat.mul_add n _ 13] at *
      omega
    · have hzflag : matchFlag (slots 2) (z.view x) =
          (readStoredRecord n cap is.length bank.length suffix).isSome := by
        rw [show matchFlag (slots 2) (z.view x) = matchFlag (slots 2) (q.view x) by
          simp only [matchFlag, Registers.view, hzc (slots 2) (hn (by decide))]]
        change matchFlag (slots 2) (q.view x) = _ at hqf
        rw [hqf]
        cases hE : readExponentInBank cap is.length bank.length rest <;>
          simp [readStoredRecord, hparse, hE]
      exact hzflag
    · exact (hzc _ (hn (by decide))).trans
        ((hqkeep _ (hdis 4) (hn (by decide)) (hn (by decide))).trans hs4)
    · intro j hj hj1 hj2 hj5
      exact (hzc _ hj5).trans ((hqkeep j hj hj1 hj2).trans (hkeepS j hj1 hj2 hj5))
    · intro p tail h
      cases hE : readExponentInBank cap is.length bank.length rest with
      | none => simp [readStoredRecord, hparse, hE] at h
      | some v =>
        rcases v with ⟨e, tail'⟩
        simp [readStoredRecord, hparse, hE] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hq1, hqst, hqh⟩ := hqval e tail' hE
        refine ⟨by rw [hsplit, readExponentInBank_some hE, List.append_assoc],
          (hzc _ (hn (by decide))).trans hq1, putStack_same _ _ _, ⟨hqst.1, ?_⟩, ?_⟩
        · exact (map_stack_eq_of_eqOn
            (fun j hj => hzc j (fun he => hdis 5 (he ▸ hj)))).trans hqst.2
        · rw [show z.head = q.head from rfl, hqh, hpart.2]

end RecordStorage

section WordStorage

variable {k : ℕ}

open private putStack putStack_same putStack_other nat_read_inverse idle idle_executes
  ItemExecution topBit from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_06_ValidateInput

/-- An execution fixes the result even when the cost certificate is omitted. -/
private theorem executes_result_unique {k : ℕ} {x : Bits} {p : Program k}
    {r z z' : Registers k} {t t' : ℕ}
    (h : p.Executes x r z t) (h' : p.Executes x r z' t') : z = z' := by
  induction h generalizing z' t' with
  | edit => cases h'; rfl
  | seq _ _ ih₁ ih₂ =>
    cases h' with
    | seq h₁ h₂ =>
      obtain rfl := ih₁ h₁
      exact ih₂ h₂
  | yes ht _ ih =>
    cases h' with
    | yes _ h => exact ih h
    | no hf _ => simp [ht] at hf
  | no hf _ ih =>
    cases h' with
    | no _ h => exact ih h
    | yes ht _ => simp [hf] at ht
  | done hf =>
    cases h' with
    | done => rfl
    | next ht _ _ => simp [hf] at ht
  | next ht _ _ ih₁ ih₂ =>
    cases h' with
    | done hf => simp [ht] at hf
    | next _ h₁ h₂ =>
      obtain rfl := ih₁ h₁
      exact ih₂ h₂

/-- Carry a state property through the count loop, including a failed final item. -/
private theorem readCounted_preserves {α μ : Type} (x : Bits)
    (counter scratch flag : Fin k) (hc : counter ≠ scratch)
    (item : Program k) (read : μ → Parser α) (step : μ → α → μ)
    (repr : μ → Registers k → Prop) (P : Registers k → Prop)
    (hkeep : ∀ state r bs, repr state r → repr state (putStack r counter bs))
    (hP : ∀ r bs, P r → P (putStack r counter bs))
    (hitem : ∀ (pre suffix : Bits) (r : Registers k) (state : μ),
      x = pre ++ suffix → r.head = pre.length → repr state r →
      r.stack scratch = [] → P r →
      ∃ z t, item.Executes x r z t ∧ P z ∧
        z.stack counter = r.stack counter ∧ z.stack scratch = [] ∧
        match read state suffix with
        | none => topBit z flag = false
        | some (a, rest) =>
          ∃ part : Bits, part ≠ [] ∧ suffix = part ++ rest ∧ z.head = (pre ++ part).length ∧
            topBit z flag = true ∧ repr (step state a) z)
    (count : ℕ) (pre suffix : Bits) (r z : Registers k) (t : ℕ) (state : μ)
    (hx : x = pre ++ suffix) (hh : r.head = pre.length)
    (hr : repr state r) (hs : r.stack scratch = []) (hp : P r)
    (hn : r.stack counter = count.bits)
    (he : (readCounted counter scratch flag item).Executes x r z t) :
    P z := by
  induction count generalizing pre suffix r z t state with
  | zero =>
    cases he with
    | done => exact hp
    | next ht _ _ =>
      have hzero : r.stack counter = [] := by simpa using hn
      simp [nonemptyStack, Registers.view, hzero] at ht
  | succ n ih =>
    cases he with
    | done => exact hp
    | @next _ _ _ s _ _ _ _ hbody hloop =>
      cases hbody with
      | seq hdec hrun =>
        obtain ⟨a, _, ha⟩ :=
          decrementBits_executes x r counter scratch hc hs (n + 1) (Nat.succ_pos _) hn
        obtain rfl := executes_result_unique hdec ha
        have hs' := (putStack_other r counter scratch n.bits hc.symm).trans hs
        obtain ⟨u, b, hb, hu, huc, hus, hresult⟩ :=
          hitem pre suffix (putStack r counter n.bits) state hx hh
            (hkeep _ _ _ hr) hs' (hP _ _ hp)
        have hsame : s = u := executes_result_unique hrun hb
        subst s
        cases hread : read state suffix with
        | none =>
          rw [hread] at hresult
          cases hloop with
          | done => exact hu
          | next ht _ _ =>
            have hfalse : (u.stack flag).head? ≠ some true := by
              intro hh
              simp [topBit, hh] at hresult
            simp [nonemptyStack, Registers.view, hfalse] at ht
        | some v =>
          obtain ⟨itemValue, rest⟩ := v
          rw [hread] at hresult
          obtain ⟨part, _, hsplit, hhead, _, hrepr⟩ := hresult
          exact ih (pre ++ part) rest u z _ (step state itemValue)
            (by rw [hx, hsplit, List.append_assoc]) hhead hrepr hus hu
            (huc.trans (putStack_same _ _ _)) hloop

private theorem matchFlag_eq_topBit (j : Fin k) (r : Registers k) (x : Bits) :
    matchFlag j (r.view x) = topBit r j := by
  cases h : (r.stack j).head? with
  | none => simp [matchFlag, Registers.view, topBit, h]
  | some b => cases b <;> simp [matchFlag, Registers.view, topBit, h]

def addRecord (is : List ℕ) (p : ℕ × ℕ) : List ℕ :=
  is ++ List.replicate p.2 p.1

def readStoredWord (n width : ℕ) : Parser (List (ℕ × ℕ)) := fun input => do
  let (count, suffix) ← readNat input
  readStateItems (fun is : List ℕ => readStoredRecord n width is.length width)
    addRecord count [] suffix

def storeWord (slots : Fin 6 → Fin k) (counter : Fin k) (bank : List (Fin k)) : Program k :=
  .seq (scanNatBits (slots 0) counter (slots 2))
    (readCounted counter (slots 0) (slots 2) (storeRecord slots bank bank.length))

def wordCost (width n L : ℕ) : ℕ :=
  4 * L + 10 + (L + 1) * (4 * L + 6 + recordCost width width n L)

private theorem recordCost_mono (cap width : ℕ) {n n' L L' : ℕ}
    (hn : n ≤ n') (hL : L ≤ L') : recordCost cap width n L ≤ recordCost cap width n' L' := by
  unfold recordCost
  gcongr

theorem storeWord_executes (slots : Fin 6 → Fin k) (hinj : Function.Injective slots)
    (counter : Fin k) (hc : ∀ a, counter ≠ slots a)
    (bank : List (Fin k)) (hbank : bank.Nodup) (hdis : ∀ j, slots j ∉ bank)
    (hcb : counter ∉ bank)
    (pre suffix : Bits) (r : Registers k) (hh : r.head = pre.length)
    (n : ℕ) (hbound : r.stack (slots 3) = List.replicate n true)
    (h0 : r.stack (slots 0) = []) (h1 : r.stack (slots 1) = []) (hc0 : r.stack counter = [])
    (h4 : r.stack (slots 4) = []) (h5 : r.stack (slots 5) = [])
    (hblank : ∀ j ∈ bank, r.stack j = []) :
    ∃ z t, (storeWord slots counter bank).Executes (pre ++ suffix) r z t ∧
      t ≤ wordCost bank.length n (pre ++ suffix).length ∧
      matchFlag (slots 2) (z.view (pre ++ suffix)) = (readStoredWord n bank.length suffix).isSome ∧
      z.reversed = r.reversed ∧ z.stack (slots 0) = [] ∧
      (∀ j, j ∉ bank → j ≠ counter → j ≠ slots 1 → j ≠ slots 2 → j ≠ slots 5 →
        z.stack j = r.stack j) ∧
      ∀ items rest, readStoredWord n bank.length suffix = some (items, rest) →
        ∃ part : Bits, part ≠ [] ∧ suffix = part ++ rest ∧ z.head = (pre ++ part).length ∧
          z.stack (slots 0) = [] ∧ z.stack (slots 1) = [] ∧ z.stack counter = [] ∧
          z.stack (slots 4) = [] ∧ z.stack (slots 5) = [] ∧
          storedIndices z bank (items.foldl addRecord []) ∧ z.reversed = r.reversed ∧
          ∀ j, j ∉ bank → j ≠ counter → j ≠ slots 2 → z.stack j = r.stack j := by
  let x := pre ++ suffix
  let L := x.length
  let read (is : List ℕ) := readStoredRecord n bank.length is.length bank.length
  let ready (is : List ℕ) (s : Registers k) :=
    storedIndices s bank is ∧ s.stack (slots 1) = [] ∧ s.stack (slots 4) = [] ∧
    s.stack (slots 5) = [] ∧ s.reversed = r.reversed ∧
    ∀ j, j ∉ bank → j ≠ counter → j ≠ slots 2 → j ≠ slots 0 → s.stack j = r.stack j
  let frame (z : Registers k) :=
    z.reversed = r.reversed ∧ z.stack (slots 0) = [] ∧
    ∀ j, j ∉ bank → j ≠ counter → j ≠ slots 1 → j ≠ slots 2 → j ≠ slots 5 →
      z.stack j = r.stack j
  have hn {i j : Fin 6} (h : i ≠ j) : slots i ≠ slots j := hinj.ne h
  obtain ⟨s, t, he, ht, hs0, hsflag, hsize, hso, hkeep, hsval⟩ :=
    scanNatBits_executes (slots 0) counter (slots 2) (hn (by decide)) (hc 0).symm (hc 2)
      suffix pre r hh h0 hc0
  have hsflag' : topBit s (slots 2) = (readNat suffix).isSome := by
    cases h : (readNat suffix).isSome <;> simp [topBit, hsflag, h]
  have hwidth : suffix.length ≤ L := by simp [L, x]
  have hsFrame : frame s := ⟨hso, hs0, fun j _ hjc _ hjf _ => by
    by_cases h : j = slots 0
    · subst j
      exact hs0.trans h0.symm
    · exact hkeep j h hjc hjf⟩
  cases hnat : readNat suffix with
  | none =>
    have hf : topBit s (slots 2) = false := by simpa [hnat] using hsflag'
    have hf' : matchFlag (slots 2) (s.view x) = false := (matchFlag_eq_topBit _ _ _).trans hf
    have htest : (fun v : View k => nonemptyStack counter v && v.2 (slots 2) == some true) (s.view x) = false := by
      change (_ && matchFlag (slots 2) (s.view x)) = false
      simp [hf']
    refine ⟨s, _, Program.Executes.seq he (Program.Executes.done htest), ?_,
      by simpa [readStoredWord, hnat] using hf', hsFrame.1, hsFrame.2.1, hsFrame.2.2, by simp [readStoredWord, hnat]⟩
    change t + 1 ≤ wordCost bank.length n L
    unfold wordCost
    omega
  | some p =>
    obtain ⟨count, rest⟩ := p
    obtain ⟨hsCount, hsh⟩ := hsval count rest hnat
    have hp : suffix = encodeNat count ++ rest := nat_read_inverse _ _ _ hnat
    have hxp : x = (pre ++ encodeNat count) ++ rest := by simp [x, hp, List.append_assoc]
    have hsHead : s.head = (pre ++ encodeNat count).length := by
      rw [hsh, hh, List.length_append, Nat.cast_add]
    have hframeS (j) (hjb : j ∈ bank) : s.stack j = r.stack j :=
      hkeep j (fun h => hdis 0 (h ▸ hjb)) (fun h => hcb (h ▸ hjb)) (fun h => hdis 2 (h ▸ hjb))
    have hsReady : ready [] s :=
      ⟨storedIndices_nil (fun j hj => (hframeS j hj).trans (hblank j hj)),
        (hkeep _ (hn (by decide)) (hc 1).symm (hn (by decide))).trans h1,
        (hkeep _ (hn (by decide)) (hc 4).symm (hn (by decide))).trans h4,
        (hkeep _ (hn (by decide)) (hc 5).symm (hn (by decide))).trans h5,
        hso, fun j _ hjc hjf hjs => hkeep j hjs hjc hjf⟩
    have hstable : ∀ is s bs, ready is s → ready is (putStack s counter bs) := by
      intro is s bs h
      refine ⟨⟨h.1.1, ?_⟩, ?_, ?_, ?_, h.2.2.2.2.1, ?_⟩
      · exact (map_stack_eq_of_eqOn
          (fun j hj => putStack_other _ _ _ _ (show j ≠ counter from fun he => hcb (he ▸ hj)))).trans h.1.2
      · exact (putStack_other _ _ _ _ (hc 1).symm).trans h.2.1
      · exact (putStack_other _ _ _ _ (hc 4).symm).trans h.2.2.1
      · exact (putStack_other _ _ _ _ (hc 5).symm).trans h.2.2.2.1
      · intro j hj hjc hjf hjs
        exact (putStack_other _ _ _ _ hjc).trans (h.2.2.2.2.2 j hj hjc hjf hjs)
    have hitem : ∀ (p sf : Bits) (a : Registers k) (is : List ℕ),
        x = p ++ sf → a.head = p.length → ready is a → a.stack (slots 0) = [] →
        ∃ z v, (storeRecord slots bank bank.length).Executes x a z v ∧
          v ≤ recordCost bank.length bank.length n L ∧
          z.stack counter = a.stack counter ∧ z.stack (slots 0) = [] ∧ frame z ∧
          match read is sf with
          | none => topBit z (slots 2) = false
          | some (item, tail) =>
            ∃ part : Bits, part ≠ [] ∧ sf = part ++ tail ∧ z.head = (p ++ part).length ∧
              topBit z (slots 2) = true ∧ ready (addRecord is item) z := by
      intro p sf a is hxa ha hready ha0
      have hba : a.stack (slots 3) = List.replicate n true :=
        (hready.2.2.2.2.2 (slots 3) (hdis 3) (hc 3).symm (hn (by decide)) (hn (by decide))).trans hbound
      obtain ⟨z, v, hv, hvt, hzf, hz0, hz4, hzo, hzkeep, hzval⟩ :=
        storeRecord_executes slots hinj bank hbank hdis bank.length p sf a ha n hba
          ha0 hready.2.1 hready.2.2.1 hready.2.2.2.1 is hready.1
      rw [← hxa] at hv
      have hL : sf.length ≤ L := by dsimp [L]; rw [hxa]; simp
      have htop : topBit z (slots 2) = (read is sf).isSome := by
        simpa only [matchFlag_eq_topBit, read] using hzf
      refine ⟨z, v, hv, hvt.trans (recordCost_mono _ _ le_rfl hL),
        hzkeep counter hcb (hc 1) (hc 2) (hc 5), hz0, ?_, ?_⟩
      · refine ⟨hzo.trans hready.2.2.2.2.1, hz0, fun j hj hjc hj1 hj2 hj5 => ?_⟩
        by_cases h : j = slots 0
        · subst j
          exact hz0.trans h0.symm
        · exact (hzkeep j hj hj1 hj2 hj5).trans (hready.2.2.2.2.2 j hj hjc hj2 h)
      cases hread : read is sf with
      | none => simpa [hread] using htop
      | some q =>
        obtain ⟨item, tail⟩ := q
        obtain ⟨hpart, hz1, hz5, hzbank, hzh⟩ := hzval item tail hread
        refine ⟨encodeNat item.1 ++ encodeNat item.2, ?_, hpart, ?_,
          by simpa [hread] using htop, ⟨hzbank, hz1, hz4, hz5, hzo.trans hready.2.2.2.2.1, ?_⟩⟩
        · have hh₁ := JointGeometry.BinaryModel.encodeNat_length item.1
          intro hnil
          have hz := congrArg List.length hnil
          simp only [List.length_append, List.length_nil] at hz
          rw [show (encodeNat item.1).length = 2 * item.1.size + 1 from hh₁] at hz
          omega
        · rw [hzh, ha]
          simp [List.length_append]
          omega
        · intro j hj hjc hjf hjs
          by_cases hj1 : j = slots 1
          · subst j
            exact hz1.trans h1.symm
          by_cases hj5 : j = slots 5
          · subst j
            exact hz5.trans h5.symm
          exact (hzkeep j hj hj1 hjf hj5).trans (hready.2.2.2.2.2 j hj hjc hjf hjs)
    have hcw : count.bits.length ≤ L := by rw [← hsCount]; exact hsize.trans hwidth
    have hsF : topBit s (slots 2) = true := by simpa [hnat] using hsflag'
    obtain ⟨z, u, hu, hut, hres⟩ := readCounted_executes x counter (slots 0) (slots 2)
      (hc 0) (hc 2).symm (storeRecord slots bank bank.length) (recordCost bank.length bank.length n L)
      L read addRecord ready hstable (by
        intro p sf a is hx hh hr hs _
        obtain ⟨z, t, he, ht, hc, hs, _, hresult⟩ := hitem p sf a is hx hh hr hs
        refine ⟨z, t, he, ht, hc, hs, ?_⟩
        cases h : read is sf with
        | none => simpa [h] using hresult
        | some val =>
          rcases val with ⟨a, b⟩
          simpa [h] using hresult) rest (pre ++ encodeNat count) s [] count hxp
      hsHead hsReady hs0 hsF hsCount hcw
    have hrest : rest.length ≤ L := by change rest.length ≤ x.length; rw [hxp]; simp only [List.length_append]; omega
    have hbt : u ≤ (L + 1) * (4 * L + 6 + recordCost bank.length bank.length n L) + 1 :=
      hut.trans (by gcongr)
    have hread : readStoredWord n bank.length suffix = readStateItems read addRecord count [] rest := by
      simp [readStoredWord, hnat, read]
    have hzFrame : frame z := by
      apply readCounted_preserves x counter (slots 0) (slots 2) (hc 0)
        (storeRecord slots bank bank.length) read addRecord ready frame hstable
        _ _ count (pre ++ encodeNat count) rest s z u [] hxp hsHead hsReady hs0 hsFrame hsCount hu
      · intro a bs h
        exact ⟨h.1, (putStack_other _ _ _ _ (hc 0).symm).trans h.2.1,
          fun j hj hcb h1 h2 h5 => (putStack_other _ _ _ _ hcb).trans (h.2.2 j hj hcb h1 h2 h5)⟩
      · intro p sf a is hx hh hr hs _
        obtain ⟨z, t, he, _, hc, hs, hf, hresult⟩ := hitem p sf a is hx hh hr hs
        refine ⟨z, t, he, hf, hc, hs, ?_⟩
        cases h : read is sf with
        | none => simpa [h] using hresult
        | some val =>
          rcases val with ⟨a, b⟩
          simpa [h] using hresult
    refine ⟨z, _, Program.Executes.seq he hu, ?_, ?_, hzFrame.1, hzFrame.2.1, hzFrame.2.2, ?_⟩
    · change t + u ≤ wordCost bank.length n L
      unfold wordCost
      omega
    · rw [hread, matchFlag_eq_topBit]
      cases he' : readStateItems read addRecord count [] rest with
      | none => simpa [he'] using hres
      | some p =>
        rw [he'] at hres
        obtain ⟨_, _, _, hzflag, _, _, _⟩ := hres
        exact hzflag
    · intro items rest' h
      rw [hread] at h
      rw [h] at hres
      obtain ⟨part, hp', hzhead, _, hzc, hz0, hzrep⟩ := hres
      refine ⟨encodeNat count ++ part, ?_, ?_, by simpa [List.append_assoc] using hzhead,
        hz0, hzrep.2.1, hzc, hzrep.2.2.1, hzrep.2.2.2.1, hzrep.1, hzrep.2.2.2.2.1, ?_⟩
      · have hlen := JointGeometry.BinaryModel.encodeNat_length count
        intro hn
        have hlen' := congrArg List.length hn
        simp only [List.length_append, List.length_nil] at hlen'
        rw [show (encodeNat count).length = 2 * count.size + 1 from hlen] at hlen'
        omega
      · rw [hp, hp', List.append_assoc]
      · intro j hj hjc hjf
        by_cases h : j = slots 0
        · subst j
          exact hz0.trans h0.symm
        exact hzrep.2.2.2.2.2 j hj hjc hjf h

private def rawRecords {n : ℕ} (w : WordData n) : List (ℕ × ℕ) :=
  w.map fun (i, e) => (i.val, e)

private theorem readStoredRecord_encode {n width : ℕ} (is : List ℕ) (i : Fin n)
    (e : ℕ) (rest : Bits) (h : is.length + e ≤ width) :
    readStoredRecord (n - 1) width is.length width (encodeNat i.val ++ encodeNat e ++ rest) =
      some ((i.val, e), rest) := by
  have hi := JointGeometry.BinaryModel.readNat_encodeNat i.val (encodeNat e ++ rest)
  have he := JointGeometry.BinaryModel.readNat_encodeNat e rest
  have hb : e ≤ width := by omega
  simp [readStoredRecord, readBoundedNat, readExponentInBank, List.append_assoc,
    show readNat (encodeNat i.val ++ (encodeNat e ++ rest)) = some (i.val, encodeNat e ++ rest) from hi,
    show readNat (encodeNat e ++ rest) = some (e, rest) from he, (show i.val ≤ n - 1 by omega), hb, h]

private theorem weight_cons {n : ℕ} (i : Fin n) (e : ℕ) (w : WordData n) :
    weight ((i, e) :: w) = e + weight w := rfl

private theorem readStateRecords_encode {n width : ℕ} (w : WordData n) (is : List ℕ) (rest : Bits)
    (h : is.length + weight w ≤ width) :
    readStateItems (fun is : List ℕ => readStoredRecord (n - 1) width is.length width)
      addRecord w.length is (w.flatMap (encodePair encodeSymbol encodeNat) ++ rest) =
        some (rawRecords w, rest) := by
  induction w generalizing is with
  | nil => rfl
  | cons p w ih =>
    obtain ⟨i, e⟩ := p
    rw [weight_cons] at h
    have h₁ : is.length + e ≤ width := by omega
    have h₂ : (addRecord is (i.val, e)).length + weight w ≤ width := by
      simpa [addRecord, Nat.add_assoc] using h
    have hr := readStoredRecord_encode is i e (w.flatMap (encodePair encodeSymbol encodeNat) ++ rest) h₁
    simp only [List.append_assoc] at hr
    simp [List.flatMap_cons, List.append_assoc, encodePair, encodeSymbol, readStateItems,
      hr, ih _ h₂, rawRecords]

theorem readStoredWord_encodeWord {n width : ℕ} (w : WordData n) (rest : Bits)
    (h : WordDefs.length w.value ≤ width) :
    readStoredWord (n - 1) width (encodeWord w ++ rest) = some (rawRecords w, rest) := by
  have hr := JointGeometry.BinaryModel.readNat_encodeNat w.length
    (w.flatMap (encodePair encodeSymbol encodeNat) ++ rest)
  have hw : ([] : List ℕ).length + weight w ≤ width := by simpa [weight_eq_length] using h
  simp [readStoredWord, encodeWord, encodeList, List.append_assoc,
    show readNat (encodeNat w.length ++ (w.flatMap (encodePair encodeSymbol encodeNat) ++ rest)) =
      some (w.length, w.flatMap (encodePair encodeSymbol encodeNat) ++ rest) from hr,
    readStateRecords_encode w [] rest hw]

theorem fold_rawRecords {n : ℕ} (w : WordData n) (is : List ℕ) :
    (rawRecords w).foldl addRecord is = is ++ (occurrences w).map Fin.val := by
  induction w generalizing is with
  | nil => simp [rawRecords, occurrences, DenseReadWord.occurrences]
  | cons p w ih =>
    obtain ⟨i, e⟩ := p
    change (rawRecords w).foldl addRecord (addRecord is (i.val, e)) =
      is ++ (List.replicate e i ++ occurrences w).map Fin.val
    simp [ih, addRecord, List.append_assoc]


end WordStorage

section DecodedWord

open private nat_read_inverse from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_06_ValidateInput

private theorem readStoredRecords_sound {n width : ℕ} (hn : 0 < n)
    (count : ℕ) (is : List ℕ) (input rest : Bits) (items : List (ℕ × ℕ))
    (h : readStateItems (fun is : List ℕ => readStoredRecord (n - 1) width is.length width)
      addRecord count is input = some (items, rest)) :
    ∃ w : WordData n, rawRecords w = items ∧ w.length = count ∧
      input = w.flatMap (encodePair encodeSymbol encodeNat) ++ rest := by
  induction count generalizing is input items with
  | zero =>
    simp [readStateItems] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], rfl, rfl, rfl⟩
  | succ count ih =>
    simp only [readStateItems] at h
    cases hi : readBoundedNat (n - 1) input with
    | none => simp [readStoredRecord, hi] at h
    | some ir =>
      obtain ⟨i, afterIndex⟩ := ir
      cases he : readExponentInBank width is.length width afterIndex with
      | none => simp [readStoredRecord, hi, he] at h
      | some er =>
        obtain ⟨e, afterExponent⟩ := er
        have hitem : readStoredRecord (n - 1) width is.length width input =
            some ((i, e), afterExponent) := by simp [readStoredRecord, hi, he]
        rw [hitem] at h
        change ((readStateItems
          (fun is : List ℕ => readStoredRecord (n - 1) width is.length width)
          addRecord count (addRecord is (i, e)) afterExponent).bind
          (fun p => some ((i, e) :: p.1, p.2))) = some (items, rest) at h
        cases ht : readStateItems
            (fun is : List ℕ => readStoredRecord (n - 1) width is.length width)
            addRecord count (addRecord is (i, e)) afterExponent with
        | none => simp [ht] at h
        | some tr =>
          obtain ⟨records, tail⟩ := tr
          simp [ht] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨w, hw, hl, htail⟩ := ih _ _ _ ht
          obtain ⟨hiBound, hindex⟩ := readBoundedNat_some hi
          have hexponent := readExponentInBank_some he
          let j : Fin n := ⟨i, by omega⟩
          refine ⟨(j, e) :: w, ?_, by simp [hl], ?_⟩
          · simp [rawRecords, j, ← hw]
          · simp [hindex, hexponent, htail, encodePair, encodeSymbol, j, List.append_assoc]

theorem readStoredWord_sound {n width : ℕ} (hn : 0 < n)
    {input rest : Bits} {items : List (ℕ × ℕ)}
    (h : readStoredWord (n - 1) width input = some (items, rest)) :
    ∃ w : WordData n, rawRecords w = items ∧ input = encodeWord w ++ rest := by
  unfold readStoredWord at h
  cases hc : readNat input with
  | none => simp [hc] at h
  | some cr =>
    obtain ⟨count, afterCount⟩ := cr
    rw [hc] at h
    change readStateItems _ _ count [] afterCount = _ at h
    obtain ⟨w, hw, hl, ht⟩ := readStoredRecords_sound hn count [] afterCount rest items h
    refine ⟨w, hw, ?_⟩
    rw [nat_read_inverse _ _ _ hc, ht]
    simp [encodeWord, encodeList, hl, List.append_assoc]

end DecodedWord


private def wordCostCoefficient (width : ℕ) : ℕ :=
  89 + 3 * width.size + width * (width + 10)

private theorem wordCost_le_cubic (width n L : ℕ) (hn : n ≤ L) :
    wordCost width n L ≤ wordCostCoefficient width * (L + 1)^3 := by
  let q := L + 1
  have hq : 1 ≤ q := by simp [q]
  have hL : L ≤ q := by simp [q]
  have hnq := hn.trans hL
  have hq2 : q ≤ q * q := by simpa using Nat.mul_le_mul_left q hq
  have hone : 1 ≤ q * q := hq.trans hq2
  have hw : width ≤ width * q := by simpa using Nat.mul_le_mul_left width hq
  have hrec : recordCost width width n L ≤
      (65 + 3 * width.size + width * (width + 10)) * (q * q) := by
    unfold recordCost
    calc
      _ ≤ 10 * (q * q) + 36 * (q * q) + q * (4 * q + 15 * q) +
          (3 * width.size) * (q * q) + width * (width * q + 4 * q + 6 * q) * q := by
        apply Nat.add_le_add
        · have h36 : 36 ≤ 36 * (q * q) := by
            simpa using Nat.mul_le_mul_left 36 hone
          have hsize : 3 * width.size ≤ (3 * width.size) * (q * q) := by
            simpa using Nat.mul_le_mul_left (3 * width.size) hone
          have h15 : 15 ≤ 15 * q := by simpa using Nat.mul_le_mul_left 15 hq
          gcongr
          exact hL.trans hq2
        · have h6 : 6 ≤ 6 * q := by simpa using Nat.mul_le_mul_left 6 hq
          have hm : width * (width + 4 * n + 6) ≤
              width * (width * q + 4 * q + 6 * q) := by gcongr
          exact hm.trans (by simpa using
            Nat.mul_le_mul_left (width * (width * q + 4 * q + 6 * q)) hq)
      _ = _ := by ring
  have hq3 : q * q ≤ q^3 := by
    rw [show q^3 = (q * q) * q by ring]
    simpa using Nat.mul_le_mul_left (q * q) hq
  have h10 : 10 ≤ 10 * q^3 := by
    simpa using Nat.mul_le_mul_left 10 (hone.trans hq3)
  have h6 : 6 ≤ 6 * (q * q) := by simpa using Nat.mul_le_mul_left 6 hone
  unfold wordCost wordCostCoefficient
  change 4 * L + 10 + q * (4 * L + 6 + recordCost width width n L) ≤ _
  calc
    _ ≤ 4 * q^3 + 10 * q^3 +
        q * (4 * (q * q) + 6 * (q * q) +
          (65 + 3 * width.size + width * (width + 10)) * (q * q)) := by
      have hL2 := hL.trans hq2
      have hL3 := hL2.trans hq3
      gcongr
    _ = _ := by change _ = _ * q^3; ring

/-- The concrete reader implements the framed-word contract at any input head. -/
theorem storeWord_executes_checked {k : ℕ} (slots : Fin 6 → Fin k)
    (counter : Fin k) (bank : List (Fin k)) (hinj : Function.Injective slots)
    (hc : ∀ a, counter ≠ slots a) (hbank : bank.Nodup)
    (hdis : ∀ a, slots a ∉ bank) (hcb : counter ∉ bank) :
    DenseReadWord.ReaderContract slots counter bank (storeWord slots counter bank) := by
  refine ⟨wordCostCoefficient bank.length, ?_⟩
  intro pre suffix r n hn hnL hh hbound h0 h1 hcounter h4 h5 hblank
  obtain ⟨z, t, he, ht, hf, hout, hz0, hframe, hsuccess⟩ :=
    storeWord_executes slots hinj counter hc bank hbank hdis hcb pre suffix r hh
      (n - 1) hbound h0 h1 hcounter h4 h5 hblank
  refine ⟨z, t, he, ht.trans (wordCost_le_cubic _ _ _ (by omega)), hout, ?_, ?_, hz0, ?_⟩
  · intro j hj hjc _ hj1 hj2 _ hj5
    exact hframe j hj hjc hj1 hj2 hj5
  · intro w rest hs hw
    have hp := readStoredWord_encodeWord w rest hw
    rw [hs, hp] at hf
    exact beq_iff_eq.mp hf
  · change (if matchFlag (slots 2) (z.view (pre ++ suffix)) then _ else True)
    rw [hf]
    cases h : readStoredWord (n - 1) bank.length suffix with
    | none => trivial
    | some result =>
      obtain ⟨items, rest⟩ := result
      obtain ⟨part, hne, hsplit, hhead, _, hz1, hzc, hz4, hz5, hbankRep, _, _⟩ :=
        hsuccess items rest h
      obtain ⟨w, hw, hs⟩ := readStoredWord_sound hn h
      have hpart : part = encodeWord w := List.append_cancel_right (hsplit.symm.trans hs)
      subst part
      have hread : readWord n suffix = some (w, rest) := by
        rw [hs]
        exact JointGeometry.BinaryModel.readWord_encodeWord n w rest
      rw [← hw, fold_rawRecords, List.nil_append] at hbankRep
      have hweight : WordDefs.length w.value ≤ bank.length := by
        simpa only [List.length_map, occurrences_length] using hbankRep.1
      exact ⟨w, rest, hne, hs, hread, hhead, hweight, hbankRep, hz1, hzc, hz4, hz5⟩

theorem reader_exists : DenseReadWord.ReaderExists := by
  intro k slots counter bank hinj hc hbank hdis hcb
  exact ⟨storeWord slots counter bank, storeWord_executes_checked slots counter bank
    hinj hc hbank hdis hcb⟩

end JointGeometry.ReplacementReduction.DensePrinting
