import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_06_DenseReadWord
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_06_DenseEmitArray
import Batteries.Tactic.OpenPrivate
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.Permutation

namespace JointGeometry.ReplacementReduction.DensePrinting

open Specs.JointGeometry
open Specs.JointGeometry.BinaryModel
open Specs.JointGeometry.ReplacementReduction
open Specs.JointGeometry.Transducers

def sameWord {n : ℕ} (u v : WordData n) : Bool :=
  (List.finRange n).all fun i => decide (multiplicity u i = multiplicity v i)

theorem sameWord_eq_true {n : ℕ} (u v : WordData n) :
    sameWord u v = true ↔ u.value = v.value := by
  simp only [sameWord, List.all_eq_true, decide_eq_true_eq, List.mem_finRange, true_implies,
    multiplicity_eq_value]
  exact Finsupp.ext_iff.symm

/-- The two matching sides cancel, and neither matching also produces zero. -/
def coefficient {n : ℕ} (u v w : WordData n) : ℚ :=
  (if sameWord u w then 1 else 0) - (if sameWord v w then 1 else 0)

theorem coefficient_eq {n : ℕ} (u v w : WordData n) :
    coefficient u v w = (difference u v).value.coeff w.value := by
  have h : (difference u v).value =
      MvPolynomial.monomial u.value 1 - MvPolynomial.monomial v.value 1 := by
    simp [difference, PolynomialData.value, sub_eq_add_neg]
  rw [h]
  let f : MvPolynomial (Fin n) ℚ →+ ℚ := MvPolynomial.coeffAddMonoidHom w.value
  change _ = f (_ - _)
  rw [map_sub]
  change _ = (MvPolynomial.monomial u.value (1 : ℚ)).coeff w.value -
    (MvPolynomial.monomial v.value (1 : ℚ)).coeff w.value
  simp [coefficient, sameWord_eq_true]

theorem coefficient_mem {n : ℕ} (u v w : WordData n) :
    coefficient u v w = 0 ∨ coefficient u v w = 1 ∨ coefficient u v w = -1 := by
  cases hu : sameWord u w <;> cases hv : sameWord v w <;> simp [coefficient, hu, hv]

def denseDifference {n : ℕ} (k : ℕ) (u v : WordData n) : List ℚ :=
  (denseWords n k).map (coefficient u v)

theorem denseDifference_eq {n : ℕ} (k : ℕ) (u v : WordData n) :
    denseDifference k u v = denseCoefficients k (difference u v) := by
  unfold denseDifference denseCoefficients
  exact List.map_congr_left fun w _ => coefficient_eq u v w

theorem tuples_length (n k : ℕ) : (tuples n k).length = (n + 1) ^ k := by
  induction k with
  | zero => simp [tuples]
  | succ k ih =>
    simp [tuples, List.length_flatMap, List.map_const', ih, pow_succ, Nat.mul_comm]

theorem denseWords_length_le (n k : ℕ) : (denseWords n k).length ≤ (n + 1) ^ k := by
  simpa only [denseWords, List.length_map, tuples_length] using
    (List.length_filter_le (fun t => decide (t.Pairwise (· ≤ ·))) (tuples n k))

/-- The last digit is padding, so it does not affect variable multiplicities. -/
def unpad {n : ℕ} (digits : List (Fin (n + 1))) : WordData n :=
  digits.filterMap fun j => if h : j.val < n then some (⟨j.val, h⟩, 1) else none

theorem unpad_multiplicity {n : ℕ} (digits : List (Fin (n + 1))) (i : Fin n) :
    multiplicity (unpad digits) i = digits.count i.castSucc := by
  induction digits with
  | nil => rfl
  | cons j digits ih =>
    by_cases hj : j.val < n
    · have he : (⟨j.val, hj⟩ : Fin n) = i ↔ j = i.castSucc := by
        simp [Fin.ext_iff]
      rw [show unpad (j :: digits) = (⟨j.val, hj⟩, 1) :: unpad digits by simp [unpad, hj]]
      change (if (⟨j.val, hj⟩ : Fin n) = i then 1 else 0) +
        multiplicity (unpad digits) i = _
      by_cases h : j = i.castSucc <;> simp [he, h, ih, Nat.add_comm]
    · have h : j ≠ i.castSucc := fun h => hj (h.symm ▸ i.isLt)
      simpa [unpad, hj, h, List.count_cons] using ih

theorem denseWords_eq_map_unpad (n k : ℕ) :
    denseWords n k = ((tuples n k).filter fun t => decide (t.Pairwise (· ≤ ·))).map unpad :=
  rfl

theorem denseWords_count (n k : ℕ) :
    (denseWords n k).length = (tuples n k).countP fun t => decide (t.Pairwise (· ≤ ·)) := by
  rw [denseWords_eq_map_unpad, List.length_map, List.countP_eq_length_filter]

def printRecord (d : ℕ) (b : ReplacementInput) : Bits :=
  denseEncode b.arity (b.rules.map fun (u, v) => denseDifference (max d 1) u v)
    (denseDifference (max d 1) b.left b.right)

theorem printRecord_eq (d : ℕ) (b : ReplacementInput) :
    printRecord d b =
      denseEncode b.arity
        (b.rules.map fun (u, v) => denseCoefficients (max d 1) (difference u v))
        (denseCoefficients (max d 1) (difference b.left b.right)) := by
  simp only [printRecord, denseDifference_eq]

section TupleLoops

variable {k : ℕ}

abbrev loopSlots {k : ℕ} := @DenseEmitArray.loopSlots k

def digitsReady (r : Registers k) : List (Fin k × Fin k) → List ℕ → Prop
  | p :: ps, i :: is => r.stack p.2 = List.replicate i true ∧ digitsReady r ps is
  | [], [] => True
  | _, _ => False

def visitTuples (bound scratch : Fin k) (leaf : Program k) :
    List (Fin k × Fin k) → Program k
  | [] => leaf
  | p :: ps => visitRange bound p.1 p.2 scratch (visitTuples bound scratch leaf ps)

/-- The fold follows the same outer-to-inner order as the frozen rectangular tuples. -/
def foldTuples {α : Type} (n : ℕ) : ℕ → (List ℕ → α → α) → α → α
  | 0, f, a => f [] a
  | m + 1, f, a => (List.range n).foldl (fun s i => foldTuples n m (fun is => f (i :: is)) s) a

def tupleCost (n leafCost : ℕ) : ℕ → ℕ
  | 0 => leafCost
  | m + 1 => n * (tupleCost n leafCost m + 8) + 4

open private putStack putStack_same putStack_other from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_06_ValidateInput

theorem visitTuples_executes {α : Type} (x : Bits) (bound scratch : Fin k) (leaf : Program k)
    (levels : List (Fin k × Fin k))
    (hlayout : (bound :: scratch :: loopSlots levels).Nodup)
    (frame : Fin k → Prop)
    (hbframe : frame bound) (hsframe : frame scratch)
    (hdframe : ∀ j ∈ loopSlots levels, frame j)
    (n cost : ℕ) (f : List ℕ → α → α) (P : α → Registers k → Prop)
    (stable : ∀ j ∈ loopSlots levels, ∀ a r bs, P a (putStack r j bs) ↔ P a r)
    (runLeaf : ∀ is a r, (∀ i ∈ is, i < n) → digitsReady r levels is → P a r →
      ∃ z t, leaf.Executes x r z t ∧ t ≤ cost ∧ P (f is a) z ∧
        ∀ j, frame j → z.stack j = r.stack j)
    (a : α) (r : Registers k) (ha : P a r)
    (hbound : r.stack bound = List.replicate n true) (hscratch : r.stack scratch = [])
    (hblank : ∀ j ∈ loopSlots levels, r.stack j = []) :
    ∃ z t, (visitTuples bound scratch leaf levels).Executes x r z t ∧
      t ≤ tupleCost n cost levels.length ∧ P (foldTuples n levels.length f a) z ∧
      ∀ j, frame j → z.stack j = r.stack j := by
  induction levels generalizing f P a r with
  | nil => exact runLeaf [] a r (by simp) trivial ha
  | cons p ps ih =>
    let rem := p.1
    let digit := p.2
    have hfull : (bound :: scratch :: rem :: digit :: loopSlots ps).Nodup := hlayout
    have hb := (List.nodup_cons.mp hfull).1
    have hs := (List.nodup_cons.mp (List.nodup_cons.mp hfull).2).1
    have hr := (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hfull).2).2).1
    have hd := (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hfull).2).2).2
    have hbr : bound ≠ rem := fun h => hb (by simp [h])
    have hbs : bound ≠ scratch := fun h => hb (by simp [h])
    have hbd : bound ≠ digit := fun h => hb (by simp [h])
    have hrs : rem ≠ scratch := fun h => hs (by simp [h])
    have hsd : scratch ≠ digit := fun h => hs (by simp [h])
    have hrd : rem ≠ digit := fun h => hr (by simp [h])
    have hrps : rem ∉ loopSlots ps := fun h => hr (by simp [h])
    have hdps : digit ∉ loopSlots ps := (List.nodup_cons.mp hd).1
    have htail : (bound :: scratch :: loopSlots ps).Nodup := by
      refine List.nodup_cons.mpr ⟨fun h => hb ?_, List.nodup_cons.mpr ⟨fun h => hs ?_, (List.nodup_cons.mp hd).2⟩⟩
      · simpa only [List.mem_cons, or_assoc] using
          show bound = scratch ∨ bound = rem ∨ bound = digit ∨ bound ∈ loopSlots ps from
            (List.mem_cons.mp h).imp_right (fun h => Or.inr (Or.inr h))
      · simp [h]
    have hremmem : rem ∈ loopSlots (p :: ps) := by simp [DenseEmitArray.loopSlots, rem]
    have hdigitmem : digit ∈ loopSlots (p :: ps) := by simp [DenseEmitArray.loopSlots, digit]
    have hsubset : ∀ j ∈ loopSlots ps, j ∈ loopSlots (p :: ps) := by
      intro j hj
      exact List.mem_append_right [p.1, p.2] hj
    let g : α → ℕ → α := fun s i => foldTuples n ps.length (fun is => f (i :: is)) s
    let I : ℕ → Registers k → Prop := fun i q =>
      P ((List.range i).foldl g a) q ∧
      ∀ j, frame j → j ≠ rem → j ≠ digit → q.stack j = r.stack j
    have sr : ∀ i q bs, I i (putStack q rem bs) ↔ I i q := by
      intro i q bs
      simp only [I, stable rem hremmem]
      apply and_congr Iff.rfl
      constructor <;> intro h j hj hrem hdigit
      · simpa only [putStack_other _ _ _ _ hrem] using h j hj hrem hdigit
      · simpa only [putStack_other _ _ _ _ hrem] using h j hj hrem hdigit
    have sd : ∀ i q bs, I i (putStack q digit bs) ↔ I i q := by
      intro i q bs
      simp only [I, stable digit hdigitmem]
      apply and_congr Iff.rfl
      constructor <;> intro h j hj hrem hdigit
      · simpa only [putStack_other _ _ _ _ hdigit] using h j hj hrem hdigit
      · simpa only [putStack_other _ _ _ _ hdigit] using h j hj hrem hdigit
    have step : ∀ i q, i < n → I i q → q.stack digit = List.replicate i true →
        ∃ z t, (visitTuples bound scratch leaf ps).Executes x q z t ∧
          t ≤ tupleCost n cost ps.length ∧ I (i + 1) z ∧
          z.stack rem = q.stack rem ∧ z.stack digit = q.stack digit := by
      intro i q hi hq hqd
      have hleaf : ∀ is a r, (∀ v ∈ is, v < n) → digitsReady r ps is →
          (P a r ∧ r.stack digit = List.replicate i true) →
          ∃ z t, leaf.Executes x r z t ∧ t ≤ cost ∧
            (P (f (i :: is) a) z ∧ z.stack digit = List.replicate i true) ∧
            ∀ j, frame j → z.stack j = r.stack j := by
        intro is b u his huis hp
        have hv : ∀ v ∈ i :: is, v < n := by simpa using And.intro hi his
        obtain ⟨z, t, hz, ht, hpz, hf⟩ := runLeaf (i :: is) b u hv ⟨hp.2, huis⟩ hp.1
        exact ⟨z, t, hz, ht, ⟨hpz, (hf _ (hdframe _ hdigitmem)).trans hp.2⟩, hf⟩
      have hblank' : ∀ j ∈ loopSlots ps, q.stack j = [] := by
        intro j hj
        rw [hq.2 j (hdframe j (hsubset j hj))
          (fun h => hrps (h ▸ hj)) (fun h => hdps (h ▸ hj))]
        exact hblank j (hsubset j hj)
      obtain ⟨z, t, hz, ht, hpz, hf⟩ := ih htail (fun j hj => hdframe j (hsubset j hj))
        (fun is => f (i :: is)) (fun b u => P b u ∧ u.stack digit = List.replicate i true)
        (fun j hj b u bs => by
          have hneq : digit ≠ j := fun h => hdps (h.symm ▸ hj)
          rw [putStack_other _ _ _ _ hneq, stable j (hsubset j hj)])
        hleaf ((List.range i).foldl g a) q ⟨hq.1, hqd⟩
        ((hq.2 _ hbframe hbr hbd).trans hbound)
        ((hq.2 _ hsframe hrs.symm hsd).trans hscratch) hblank'
      refine ⟨z, t, hz, ht, ⟨?_, ?_⟩, hf _ (hdframe _ hremmem), hf _ (hdframe _ hdigitmem)⟩
      · simpa [g, List.range_succ, List.foldl_append] using hpz.1
      · intro j hframe hjr hjd
        exact (hf j hframe).trans (hq.2 j hframe hjr hjd)
    obtain ⟨z, t, hz, ht, hzr, hzd, hIz⟩ :=
      visitRange_executes x bound rem digit scratch hbr hbs hrs hrd _ I n
        (tupleCost n cost ps.length) sr sd step r hbound
        (hblank _ hremmem) (hblank _ hdigitmem) hscratch ⟨ha, fun _ _ _ _ => rfl⟩
    refine ⟨z, t, hz, ?_, hIz.1, ?_⟩
    · simp only [List.length_cons, tupleCost]
      rw [Nat.mul_add n _ 8] 
      rw [Nat.mul_add n _ 2] at ht
      omega
    · intro j hj
      by_cases h : j = rem
      · subst j
        exact hzr.trans (hblank _ hremmem).symm
      by_cases h' : j = digit
      · subst j
        exact hzd.trans (hblank _ hdigitmem).symm
      exact hIz.2 j hj h h'

private theorem finRange_val (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ, List.range_succ_eq_map, List.map_cons, List.map_map, ← ih, List.map_map]
    rfl

theorem foldTuples_eq_foldl {α : Type} (n m : ℕ) (f : List ℕ → α → α) (a : α) :
    foldTuples (n + 1) m f a =
      (tuples n m).foldl (fun s is => f (is.map Fin.val) s) a := by
  induction m generalizing f a with
  | zero => rfl
  | succ m ih =>
    simp only [foldTuples, tuples, List.foldl_flatMap, List.foldl_map]
    rw [← finRange_val, List.foldl_map]
    congr 1
    funext s i
    simpa only [List.map_cons, Function.comp_apply] using ih (fun is => f (i.val :: is)) s

theorem tupleCost_mono (m : ℕ) {n n' c c' : ℕ} (hn : n ≤ n') (hc : c ≤ c') :
    tupleCost n c m ≤ tupleCost n' c' m := by
  induction m with
  | zero => exact hc
  | succ m ih =>
    exact Nat.add_le_add_right (Nat.mul_le_mul hn (Nat.add_le_add_right ih 8)) 4

noncomputable def tupleCostPoly (n leafCost : Polynomial ℕ) : ℕ → Polynomial ℕ
  | 0 => leafCost
  | m + 1 => n * (tupleCostPoly n leafCost m + 8) + 4

theorem tupleCostPoly_eval (n c : Polynomial ℕ) (m L : ℕ) :
    (tupleCostPoly n c m).eval L = tupleCost (n.eval L) (c.eval L) m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [tupleCostPoly, tupleCost, ih]

end TupleLoops
def compareOccurrences {n : ℕ} (u v : WordData n) : Bool :=
  let us := occurrences u
  let vs := occurrences v
  (us ++ vs).all fun i => decide (us.count i = vs.count i)

theorem compareOccurrences_eq_sameWord {n : ℕ} (u v : WordData n) :
    compareOccurrences u v = sameWord u v := by
  apply Bool.eq_iff_iff.mpr
  simp only [compareOccurrences, List.all_eq_true, decide_eq_true_eq,
    sameWord_eq_true, Finsupp.ext_iff, ← multiplicity_eq_value, ← occurrences_count]
  refine ⟨?_, fun h i _ => h i⟩
  intro h i
  by_cases hi : i ∈ occurrences u ++ occurrences v
  · exact h i hi
  · have hu : i ∉ occurrences u := fun hu => hi (List.mem_append_left _ hu)
    have hv : i ∉ occurrences v := fun hv => hi (List.mem_append_right _ hv)
    rw [List.count_eq_zero_of_not_mem hu, List.count_eq_zero_of_not_mem hv]

theorem sameWord_iff_occurrences_perm {n : ℕ} (u v : WordData n) :
    sameWord u v = true ↔ ((occurrences u).map Fin.val).Perm ((occurrences v).map Fin.val) := by
  rw [List.map_perm_map_iff Fin.val_injective, List.perm_iff_count, sameWord_eq_true,
    Finsupp.ext_iff]
  simp only [occurrences_count, multiplicity_eq_value]

theorem unpad_occurrences {n : ℕ} (digits : List (Fin (n + 1))) :
    (occurrences (unpad digits)).map Fin.val =
      (digits.map Fin.val).filter (fun i => decide (i < n)) := by
  induction digits with
  | nil => rfl
  | cons j js ih =>
    by_cases h : j.val < n
    · have hj : unpad (j :: js) = (⟨j.val, h⟩, 1) :: unpad js := by simp [unpad, h]
      rw [hj]
      simp [occurrences, DenseReadWord.occurrences, h, show ((unpad js).flatMap fun p => List.replicate p.2 p.1).map Fin.val =
        (js.map Fin.val).filter (fun i => decide (i < n)) from ih]
    · have hj : unpad (j :: js) = unpad js := by simp [unpad, h]
      rw [hj]
      simp [ih, h]

theorem unpad_occurrences_length_le {n : ℕ} (digits : List (Fin (n + 1))) :
    (occurrences (unpad digits)).length ≤ digits.length := by
  have hw : (occurrences (unpad digits)).length = (unpad digits).length := by
    induction digits with
    | nil => rfl
    | cons j ds ih =>
      by_cases h : j.val < n <;> simp [unpad, occurrences, DenseReadWord.occurrences, h] at ih ⊢
      · omega
      · exact ih
  rw [hw]
  exact List.length_filterMap_le _ _

section EmitCoefficient

variable {k : ℕ}

/-- Write a literal code without consulting the input or modifying work stacks. -/
def emitLiteral : Bits → Program k
  | [] => scanEdit fun _ => .keep
  | b :: bs => .seq (emitBit b) (emitLiteral bs)

theorem emitLiteral_executes (x bits : Bits) (r : Registers k) :
    (emitLiteral bits).Executes x r {r with reversed := bits.reverse ++ r.reversed}
      (bits.length + 1) := by
  induction bits generalizing r with
  | nil =>
    simpa [emitLiteral, scanEdit, Edit.apply, StackChange.apply, Move.offset] using
      (Program.Executes.edit (input := x) (fun _ => ⟨fun _ => .keep, .stay, none⟩) r)
  | cons b bs ih =>
    let s := {r with reversed := b :: r.reversed}
    have h : (emitBit b).Executes x r s 1 := by
      simpa [emitBit, scanEdit, Edit.apply, StackChange.apply, Move.offset, s] using
        (Program.Executes.edit (input := x) (fun _ => ⟨fun _ => .keep, .stay, some b⟩) r)
    have he := Program.Executes.seq h (ih s)
    have ht : 1 + (bs.length + 1) = (b :: bs).length + 1 := by simp; omega
    simpa only [emitLiteral, ht, s, List.reverse_cons, List.append_assoc,
      List.singleton_append] using he


def matchCoefficient (a b : Bool) : ℚ :=
  (if a then 1 else 0) - (if b then 1 else 0)

/-- Equal test outcomes emit zero. The other two outcomes emit the signed unit. -/
def emitCoefficient (positive negative : Fin k) : Program k :=
  .branch (matchFlag positive)
    (.branch (matchFlag negative) (emitLiteral (encodeRat 0)) (emitLiteral (encodeRat 1)))
    (.branch (matchFlag negative) (emitLiteral (encodeRat (-1))) (emitLiteral (encodeRat 0)))

theorem emitCoefficient_executes (x : Bits) (positive negative : Fin k) (r : Registers k) :
    let bits := encodeRat (matchCoefficient (matchFlag positive (r.view x))
      (matchFlag negative (r.view x)))
    ∃ t ≤ 10,
      (emitCoefficient positive negative).Executes x r
        {r with reversed := bits.reverse ++ r.reversed} t := by
  dsimp only
  cases hp : matchFlag positive (r.view x) <;> cases hn : matchFlag negative (r.view x)
  · rw [show matchCoefficient false false = 0 by simp [matchCoefficient]]
    exact ⟨1 + (1 + ((encodeRat 0).length + 1)), by decide,
      Program.Executes.no hp (Program.Executes.no hn (emitLiteral_executes x _ r))⟩
  · rw [show matchCoefficient false true = -1 by simp [matchCoefficient]]
    exact ⟨1 + (1 + ((encodeRat (-1)).length + 1)), by decide,
      Program.Executes.no hp (Program.Executes.yes hn (emitLiteral_executes x _ r))⟩
  · rw [show matchCoefficient true false = 1 by simp [matchCoefficient]]
    exact ⟨1 + (1 + ((encodeRat 1).length + 1)), by decide,
      Program.Executes.yes hp (Program.Executes.no hn (emitLiteral_executes x _ r))⟩
  · rw [show matchCoefficient true true = 0 by simp [matchCoefficient]]
    exact ⟨1 + (1 + ((encodeRat 0).length + 1)), by decide,
      Program.Executes.yes hp (Program.Executes.yes hn (emitLiteral_executes x _ r))⟩

/-- Emit a framed list count without consuming the unary tally. -/
def emitCount (src copy scratch : Fin k) : Program k :=
  .seq (copyStack src copy scratch) (emitUnaryAsNat copy scratch)

open private putStack putStack_same putStack_other topBit from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_06_ValidateInput

theorem emitCount_executes (x : Bits) (src copy scratch : Fin k)
    (hsc : src ≠ copy) (hss : src ≠ scratch) (hcs : copy ≠ scratch)
    (r : Registers k) (n : ℕ) (hsrc : r.stack src = List.replicate n true)
    (hcopy : r.stack copy = []) (hscr : r.stack scratch = []) :
    ∃ t ≤ 16 * n + 4,
      (emitCount src copy scratch).Executes x r
        {r with reversed := (encodeNat n).reverse ++ r.reversed} t := by
  let s := putStack r copy (List.replicate n true)
  have hc := copyStack_executes x r src copy scratch hsc hss hcs hscr
  rw [hsrc, hcopy, List.append_nil, List.length_replicate] at hc
  have hsscr : s.stack scratch = [] := (putStack_other _ _ _ _ hcs.symm).trans hscr
  obtain ⟨t, ht, he⟩ :=
    Transducers.emitUnaryAsNat_correct x copy scratch s n hcs (putStack_same _ _ _) hsscr
  have hstack : Function.update s.stack copy [] = r.stack := by
    funext j
    by_cases hj : j = copy <;> simp [s, putStack, Function.update, hj, hcopy]
  have he' : (emitUnaryAsNat copy scratch).Executes x s
      {r with reversed := (encodeNat n).reverse ++ r.reversed} t := by
    have hhead : s.head = r.head := rfl
    have hout : s.reversed = r.reversed := rfl
    simpa only [hstack, hhead, hout] using he
  exact ⟨_, by omega, Program.Executes.seq hc he'⟩

private theorem unaryValue_strictMono :
    StrictMono (fun n : ℕ => (List.replicate n true).foldr Nat.bit 0) := by
  apply strictMono_nat_of_lt_succ
  intro n
  simp only [List.replicate_succ, List.foldr_cons, Nat.bit_true]
  omega

/-- Binary comparison also compares the lengths of unary digit stacks.
The inputs are disposable copies; the original digits can therefore be reused. -/
theorem compareUnary_executes (x : Bits) (i j flag : Fin k)
    (hi : flag ≠ i) (hj : flag ≠ j) (r : Registers k) (a b : ℕ)
    (ha : r.stack i = List.replicate a true) (hb : r.stack j = List.replicate b true) :
    ∃ z t, (compareBinary i j flag).Executes x r z t ∧ t ≤ 2 * (a + b) + 2 ∧
      matchFlag flag (z.view x) = decide (a < b) ∧ z.stack i = [] ∧ z.stack j = [] ∧
      z.head = r.head ∧ z.reversed = r.reversed ∧
      ∀ h, h ≠ i → h ≠ j → h ≠ flag → z.stack h = r.stack h := by
  obtain ⟨z, t, he, ht, hc, hzi, hzj, hhead, hout, hkeep⟩ :=
    compareBinary_executes x i j flag hi hj r
  rw [ha, hb, List.length_replicate, List.length_replicate] at ht
  rw [ha, hb] at hc
  change topBit z flag = decide ((fun n : ℕ => (List.replicate n true).foldr Nat.bit 0) a <
    (fun n : ℕ => (List.replicate n true).foldr Nat.bit 0) b) at hc
  have hequiv := unaryValue_strictMono.lt_iff_lt (a := a) (b := b)
  have hc' : topBit z flag = decide (a < b) :=
    hc.trans (Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using hequiv))
  refine ⟨z, t, he, ht, ?_, hzi, hzj, hhead, hout, hkeep⟩
  rw [← hc']
  cases hz : (z.stack flag).head? with
  | none => simp [matchFlag, Registers.view, topBit, hz]
  | some v => cases v <;> simp [matchFlag, Registers.view, topBit, hz]

/-- Compare digits from two read-only slots using copies in two temporary
slots. The final slot receives the strict comparison flag. -/
def compareDigits (slots : Fin 6 → Fin k) : Program k :=
  .seq (copyStack (slots 0) (slots 2) (slots 4))
    (.seq (copyStack (slots 1) (slots 3) (slots 4))
      (compareBinary (slots 2) (slots 3) (slots 5)))

theorem compareDigits_executes (x : Bits) (slots : Fin 6 → Fin k) (hinj : Function.Injective slots)
    (r : Registers k) (a b : ℕ)
    (ha : r.stack (slots 0) = List.replicate a true)
    (hb : r.stack (slots 1) = List.replicate b true)
    (h₂ : r.stack (slots 2) = []) (h₃ : r.stack (slots 3) = []) (h₄ : r.stack (slots 4) = []) :
    ∃ z t, (compareDigits slots).Executes x r z t ∧ t ≤ 6 * (a + b) + 6 ∧
      matchFlag (slots 5) (z.view x) = decide (a < b) ∧
      z.stack (slots 2) = [] ∧ z.stack (slots 3) = [] ∧
      z.head = r.head ∧ z.reversed = r.reversed ∧
      ∀ i, i ≠ slots 2 → i ≠ slots 3 → i ≠ slots 5 → z.stack i = r.stack i := by
  have hn {i j : Fin 6} (h : i ≠ j) : slots i ≠ slots j := hinj.ne h
  let s := putStack r (slots 2) (List.replicate a true)
  let u := putStack s (slots 3) (List.replicate b true)
  have hs := copyStack_executes x r (slots 0) (slots 2) (slots 4)
    (hn (by decide)) (hn (by decide)) (hn (by decide)) h₄
  rw [ha, h₂, List.append_nil, List.length_replicate] at hs
  have hs₄ : s.stack (slots 4) = [] :=
    (putStack_other _ _ _ _ (hn (by decide))).trans h₄
  have hu := copyStack_executes x s (slots 1) (slots 3) (slots 4)
    (hn (by decide)) (hn (by decide)) (hn (by decide)) hs₄
  have hs₁ : s.stack (slots 1) = List.replicate b true :=
    (putStack_other _ _ _ _ (hn (by decide))).trans hb
  have hs₃ : s.stack (slots 3) = [] :=
    (putStack_other _ _ _ _ (hn (by decide))).trans h₃
  rw [hs₁, hs₃, List.append_nil, List.length_replicate] at hu
  have hu₂ : u.stack (slots 2) = List.replicate a true := by
    rw [putStack_other _ _ _ _ (hn (by decide)), putStack_same]
  obtain ⟨z, t, hz, ht, hflag, hz₂, hz₃, hhead, hout, hk⟩ :=
    compareUnary_executes x (slots 2) (slots 3) (slots 5) (hn (by decide)) (hn (by decide))
      u a b hu₂ (putStack_same _ _ _)
  refine ⟨z, _, Program.Executes.seq hs (Program.Executes.seq hu hz), by omega, hflag,
    hz₂, hz₃, hhead, hout, ?_⟩
  intro i hi hj hf
  rw [hk i hi hj hf, putStack_other _ _ _ _ hj, putStack_other _ _ _ _ hi]

private def compareSlots (tmpA tmpB scratch flag : Fin k) (p : Fin k × Fin k) : Fin 6 → Fin k :=
  ![p.1, p.2, tmpA, tmpB, scratch, flag]

open private recordFlag recordFlag_executes idle idle_executes
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_06_ValidateInput

/-- Leave a true flag on the first strict-decrease witness, or false after
all comparisons have succeeded. -/
def checkDecreases (tmpA tmpB scratch flag : Fin k) : List (Fin k × Fin k) → Program k
  | [] => recordFlag flag (fun _ => false)
  | p :: ps => .seq (compareDigits (compareSlots tmpA tmpB scratch flag p))
    (.branch (matchFlag flag) idle (checkDecreases tmpA tmpB scratch flag ps))

theorem checkDecreases_executes (x : Bits) (tmpA tmpB scratch flag : Fin k)
    (ps : List (Fin k × Fin k)) (vals : Fin k → ℕ) (L : ℕ)
    (hAf : tmpA ≠ flag) (hBf : tmpB ≠ flag)
    (hdist : ∀ p ∈ ps, Function.Injective (compareSlots tmpA tmpB scratch flag p))
    (hlim : ∀ p ∈ ps, vals p.1 ≤ L ∧ vals p.2 ≤ L)
    (r : Registers k) (hA : r.stack tmpA = []) (hB : r.stack tmpB = [])
    (hs : r.stack scratch = [])
    (hvals : ∀ p ∈ ps,
      r.stack p.1 = List.replicate (vals p.1) true ∧
      r.stack p.2 = List.replicate (vals p.2) true) :
    ∃ z t, (checkDecreases tmpA tmpB scratch flag ps).Executes x r z t ∧
      t ≤ ps.length * (12 * L + 7) + 1 ∧
      matchFlag flag (z.view x) = ps.any (fun p => decide (vals p.1 < vals p.2)) ∧
      z.stack tmpA = [] ∧ z.stack tmpB = [] ∧ z.head = r.head ∧ z.reversed = r.reversed ∧
      ∀ i, i ≠ tmpA → i ≠ tmpB → i ≠ flag → z.stack i = r.stack i := by
  induction ps generalizing r with
  | nil =>
    let z := putStack r flag (false :: r.stack flag)
    refine ⟨z, 1, recordFlag_executes x flag (fun _ => false) r, by simp, ?_, ?_, ?_,
      rfl, rfl, ?_⟩
    · simp [z, matchFlag, Registers.view]
    · exact (putStack_other _ _ _ _ hAf).trans hA
    · exact (putStack_other _ _ _ _ hBf).trans hB
    · intro i _ _ hi
      exact putStack_other _ _ _ _ hi
  | cons p ps ih =>
    have hpd := hdist p List.mem_cons_self
    obtain ⟨hp₁, hp₂⟩ := hvals p List.mem_cons_self
    obtain ⟨hl₁, hl₂⟩ := hlim p List.mem_cons_self
    obtain ⟨s, t, he, ht, hf, hsA, hsB, hehead, heout, hk⟩ :=
      compareDigits_executes x (compareSlots tmpA tmpB scratch flag p) hpd r
        (vals p.1) (vals p.2) hp₁ hp₂ hA hB hs
    change matchFlag flag (s.view x) = decide (vals p.1 < vals p.2) at hf
    have ht' : t ≤ 12 * L + 6 := by omega
    by_cases hd : vals p.1 < vals p.2
    · have hf' : matchFlag flag (s.view x) = true := by simp [hf, hd]
      refine ⟨s, _, Program.Executes.seq he (Program.Executes.yes hf' (idle_executes x s)),
        ?_, by simp [hf', hd], hsA, hsB, hehead, heout, hk⟩
      rw [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
    · have hf' : matchFlag flag (s.view x) = false := by simp [hf, hd]
      have hps : ∀ q ∈ ps,
          s.stack q.1 = List.replicate (vals q.1) true ∧
          s.stack q.2 = List.replicate (vals q.2) true := by
        intro q hq
        have hq' := List.mem_cons_of_mem p hq
        have hqd := hdist q hq'
        have hn {i j : Fin 6} (h : i ≠ j) : compareSlots tmpA tmpB scratch flag q i ≠
            compareSlots tmpA tmpB scratch flag q j := hqd.ne h
        exact ⟨(hk q.1 (hn (i := 0) (j := 2) (by decide)) (hn (i := 0) (j := 3) (by decide)) (hn (i := 0) (j := 5) (by decide))).trans (hvals q hq').1,
          (hk q.2 (hn (i := 1) (j := 2) (by decide)) (hn (i := 1) (j := 3) (by decide)) (hn (i := 1) (j := 5) (by decide))).trans (hvals q hq').2⟩
      have hns {j : Fin 6} (h : (4 : Fin 6) ≠ j) : scratch ≠
          compareSlots tmpA tmpB scratch flag p j := hpd.ne h
      have hss : s.stack scratch = [] :=
        (hk scratch (hns (by decide)) (hns (by decide)) (hns (by decide))).trans hs
      obtain ⟨z, u, hz, hu, hzflag, hzA, hzB, hzhead, hzout, hzk⟩ :=
        ih (fun q hq => hdist q (List.mem_cons_of_mem _ hq))
          (fun q hq => hlim q (List.mem_cons_of_mem _ hq)) s hsA hsB hss hps
      refine ⟨z, _, Program.Executes.seq he (Program.Executes.no hf' hz),
        ?_, by simpa [hd] using hzflag, hzA, hzB, hzhead.trans hehead, hzout.trans heout, ?_⟩
      · rw [List.length_cons, Nat.add_mul, Nat.one_mul]
        omega
      · intro i hi hj hflag
        exact (hzk i hi hj hflag).trans (hk i hi hj hflag)

/-- Check each later digit against each earlier digit. The depth is fixed,
and checking all pairs fits the frozen Pairwise filter directly. -/
def orderChecks : List (Fin k) → List (Fin k × Fin k)
  | [] => []
  | i :: rest => (rest.map fun j => (j, i)) ++ orderChecks rest

theorem orderChecks_eq_false (vals : Fin k → ℕ) (digits : List (Fin k)) :
    (orderChecks digits).any (fun p => decide (vals p.1 < vals p.2)) = false ↔
      (digits.map vals).Pairwise (· ≤ ·) := by
  induction digits with
  | nil => simp [orderChecks]
  | cons i is ih =>
    simp [orderChecks, List.any_eq_false, List.pairwise_map, List.pairwise_cons, not_lt] at ih ⊢
    exact fun _ => ih

/-- One leaf of the counting traversal: add a tally token exactly for a
nondecreasing tuple. -/
def tallyTuple (tmpA tmpB scratch flag tally : Fin k) (digits : List (Fin k)) : Program k :=
  .seq (checkDecreases tmpA tmpB scratch flag (orderChecks digits))
    (.branch (matchFlag flag) idle (recordFlag tally (fun _ => true)))

theorem tallyTuple_executes (x : Bits) (tmpA tmpB scratch flag tally : Fin k)
    (digits : List (Fin k)) (vals : Fin k → ℕ) (L : ℕ)
    (hAf : tmpA ≠ flag) (hBf : tmpB ≠ flag)
    (htA : tally ≠ tmpA) (htB : tally ≠ tmpB) (htf : tally ≠ flag)
    (hdist : ∀ p ∈ orderChecks digits, Function.Injective (compareSlots tmpA tmpB scratch flag p))
    (hlim : ∀ p ∈ orderChecks digits, vals p.1 ≤ L ∧ vals p.2 ≤ L)
    (r : Registers k) (hA : r.stack tmpA = []) (hB : r.stack tmpB = [])
    (hs : r.stack scratch = [])
    (hvals : ∀ p ∈ orderChecks digits,
      r.stack p.1 = List.replicate (vals p.1) true ∧
      r.stack p.2 = List.replicate (vals p.2) true) :
    ∃ z t, (tallyTuple tmpA tmpB scratch flag tally digits).Executes x r z t ∧
      t ≤ (orderChecks digits).length * (12 * L + 7) + 3 ∧
      z.stack tally = (if (digits.map vals).Pairwise (· ≤ ·) then [true] else []) ++ r.stack tally ∧
      z.stack tmpA = [] ∧ z.stack tmpB = [] ∧ z.head = r.head ∧ z.reversed = r.reversed ∧
      ∀ i, i ≠ tmpA → i ≠ tmpB → i ≠ flag → i ≠ tally → z.stack i = r.stack i := by
  obtain ⟨s, t, he, ht, hf, hsA, hsB, hehead, heout, hk⟩ :=
    checkDecreases_executes x tmpA tmpB scratch flag (orderChecks digits) vals L hAf hBf
      hdist hlim r hA hB hs hvals
  have hflag : matchFlag flag (s.view x) = false ↔ (digits.map vals).Pairwise (· ≤ ·) := by
    rw [hf, orderChecks_eq_false]
  by_cases h : (digits.map vals).Pairwise (· ≤ ·)
  · let z := putStack s tally (true :: s.stack tally)
    refine ⟨z, _, Program.Executes.seq he (Program.Executes.no (hflag.mpr h)
      (recordFlag_executes x tally (fun _ => true) s)), by omega, ?_, ?_, ?_,
      hehead, heout, ?_⟩
    · simp [z, h, hk tally htA htB htf]
    · exact (putStack_other _ _ _ _ htA.symm).trans hsA
    · exact (putStack_other _ _ _ _ htB.symm).trans hsB
    · intro i hi hj hf hti
      exact (putStack_other _ _ _ _ hti).trans (hk i hi hj hf)
  · have htrue : matchFlag flag (s.view x) = true :=
      Bool.eq_true_of_not_eq_false (fun he => h (hflag.mp he))
    exact ⟨s, _, Program.Executes.seq he (Program.Executes.yes htrue (idle_executes x s)),
      by omega, by simpa [h] using hk tally htA htB htf, hsA, hsB, hehead, heout,
      fun i hi hj hf _ => hk i hi hj hf⟩

private theorem orderChecks_mem {digits : List (Fin k)} {p : Fin k × Fin k}
    (hp : p ∈ orderChecks digits) : p.1 ∈ digits ∧ p.2 ∈ digits := by
  induction digits with
  | nil => simp [orderChecks] at hp
  | cons i is ih =>
    rw [orderChecks, List.mem_append] at hp
    rcases hp with hp | hp
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
      exact ⟨List.mem_cons_of_mem _ hj, List.mem_cons_self⟩
    · exact ⟨List.mem_cons_of_mem _ (ih hp).1, List.mem_cons_of_mem _ (ih hp).2⟩

private theorem digitsReady_map_length (r : Registers k) (levels : List (Fin k × Fin k))
    (is : List ℕ) (h : digitsReady r levels is) :
    (levels.map fun p => (r.stack p.2).length) = is := by
  induction levels generalizing is with
  | nil => cases is <;> simp_all [digitsReady]
  | cons p ps ih =>
    cases is with
    | nil => exact h.elim
    | cons i is =>
      obtain ⟨hd, ht⟩ := h
      simp [hd, ih is ht]

private theorem digitsReady_repr (r : Registers k) (levels : List (Fin k × Fin k))
    (is : List ℕ) (h : digitsReady r levels is) :
    ∀ j ∈ levels.map Prod.snd, r.stack j = List.replicate (r.stack j).length true := by
  induction levels generalizing is with
  | nil => simp
  | cons p ps ih =>
    cases is with
    | nil => exact h.elim
    | cons i is =>
      obtain ⟨hd, ht⟩ := h
      intro j hj
      simp only [List.map_cons, List.mem_cons] at hj
      rcases hj with h | h
      · rw [h, hd, List.length_replicate]
      · exact ih is ht j h

private theorem countFold {α : Type} (p : α → Bool) (xs : List α) (a : ℕ) :
    xs.foldl (fun n x => n + if p x then 1 else 0) a = a + xs.countP p := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => simp [List.countP_cons, ih, Nat.add_right_comm, Nat.add_assoc]

private theorem foldTuples_tally (n m a : ℕ) :
    foldTuples (n + 1) m
      (fun is t => t + if is.Pairwise (· ≤ ·) then 1 else 0) a =
      a + (denseWords n m).length := by
  rw [foldTuples_eq_foldl, denseWords_count, ← countFold]
  simp only [List.pairwise_map, Fin.le_def, decide_eq_true_eq]

def tallyTuples (bound scratch tmpA tmpB flag tally : Fin k)
    (levels : List (Fin k × Fin k)) : Program k :=
  visitTuples bound scratch (tallyTuple tmpA tmpB scratch flag tally (levels.map Prod.snd)) levels

theorem tallyTuples_executes (x : Bits) (bound scratch tmpA tmpB flag tally : Fin k)
    (levels : List (Fin k × Fin k)) (n a : ℕ) (r : Registers k)
    (hlayout : (bound :: scratch :: loopSlots levels).Nodup)
    (hAf : tmpA ≠ flag) (hBf : tmpB ≠ flag)
    (htA : tally ≠ tmpA) (htB : tally ≠ tmpB) (htf : tally ≠ flag)
    (hsA : scratch ≠ tmpA) (hsB : scratch ≠ tmpB) (hsf : scratch ≠ flag) (hst : scratch ≠ tally)
    (hbA : bound ≠ tmpA) (hbB : bound ≠ tmpB) (hbf : bound ≠ flag) (hbt : bound ≠ tally)
    (hdis : ∀ j ∈ loopSlots levels, j ≠ tmpA ∧ j ≠ tmpB ∧ j ≠ flag ∧ j ≠ tally)
    (hdist : ∀ p ∈ orderChecks (levels.map Prod.snd),
      Function.Injective (compareSlots tmpA tmpB scratch flag p))
    (hA : r.stack tmpA = []) (hB : r.stack tmpB = []) (hs : r.stack scratch = [])
    (htally : r.stack tally = List.replicate a true)
    (hb : r.stack bound = List.replicate (n + 1) true)
    (hblank : ∀ j ∈ loopSlots levels, r.stack j = []) :
    ∃ z t, (tallyTuples bound scratch tmpA tmpB flag tally levels).Executes x r z t ∧
      t ≤ tupleCost (n + 1) ((orderChecks (levels.map Prod.snd)).length * (12 * n + 7) + 3)
        levels.length ∧ z.stack tally = List.replicate (a + (denseWords n levels.length).length) true ∧
      z.stack tmpA = [] ∧ z.stack tmpB = [] ∧ z.head = r.head ∧ z.reversed = r.reversed ∧
      ∀ j, j ≠ tmpA → j ≠ tmpB → j ≠ flag → j ≠ tally → z.stack j = r.stack j := by
  let frame (j : Fin k) := j ≠ tmpA ∧ j ≠ tmpB ∧ j ≠ flag ∧ j ≠ tally
  let P (a : ℕ) (s : Registers k) := s.stack tally = List.replicate a true ∧
    s.stack tmpA = [] ∧ s.stack tmpB = [] ∧ s.stack scratch = [] ∧
    s.head = r.head ∧ s.reversed = r.reversed
  have hsl : scratch ∉ loopSlots levels :=
    fun h => (List.nodup_cons.mp (List.nodup_cons.mp hlayout).2).1 h
  have hpstable : ∀ j ∈ loopSlots levels, ∀ a s bs, P a (putStack s j bs) ↔ P a s := by
    intro j hj b s bs
    obtain ⟨hjA, hjB, _, hjt⟩ := hdis j hj
    have hsj : scratch ≠ j := fun h => hsl (h.symm ▸ hj)
    simp [P, putStack, Function.update_of_ne, hjA.symm, hjB.symm, hjt.symm, hsj]
  let f (is : List ℕ) (a : ℕ) := a + if is.Pairwise (· ≤ ·) then 1 else 0
  let cost := (orderChecks (levels.map Prod.snd)).length * (12 * n + 7) + 3
  have runLeaf : ∀ is b s, (∀ i ∈ is, i < n + 1) → digitsReady s levels is → P b s →
      ∃ u t, (tallyTuple tmpA tmpB scratch flag tally (levels.map Prod.snd)).Executes x s u t ∧
      t ≤ cost ∧ P (f is b) u ∧ ∀ j, frame j → u.stack j = s.stack j := by
    intro is b s his hd hp
    let vals (j : Fin k) := (s.stack j).length
    have hv : (levels.map Prod.snd).map vals = is := by
      simpa only [List.map_map, Function.comp_def] using digitsReady_map_length s levels is hd
    have hrepr := digitsReady_repr s levels is hd
    have hlim : ∀ p ∈ orderChecks (levels.map Prod.snd), vals p.1 ≤ n ∧ vals p.2 ≤ n := by
      intro p hp
      obtain ⟨h₁, h₂⟩ := orderChecks_mem hp
      have h (j) (hj : j ∈ levels.map Prod.snd) : vals j ≤ n :=
        Nat.le_of_lt_succ (his _ (hv ▸ List.mem_map_of_mem hj))
      exact ⟨h _ h₁, h _ h₂⟩
    obtain ⟨u, t, he, ht, hcount, huA, huB, hh, ho, hkeep⟩ :=
      tallyTuple_executes x tmpA tmpB scratch flag tally (levels.map Prod.snd)
        vals n hAf hBf htA htB htf hdist hlim s hp.2.1 hp.2.2.1 hp.2.2.2.1
        (fun p hp => let h := orderChecks_mem hp; ⟨hrepr _ h.1, hrepr _ h.2⟩)
    refine ⟨u, t, he, ht, ⟨?_, huA, huB, (hkeep _ hsA hsB hsf hst).trans hp.2.2.2.1,
      hh.trans hp.2.2.2.2.1, ho.trans hp.2.2.2.2.2⟩, fun j hj => hkeep j hj.1 hj.2.1 hj.2.2.1 hj.2.2.2⟩
    rw [hcount, hv, hp.1]
    by_cases h : is.Pairwise (· ≤ ·) <;> simp [f, h, List.replicate_succ]
  obtain ⟨z, t, hz, ht, hp, hf⟩ := visitTuples_executes x bound scratch _ levels hlayout frame
    ⟨hbA, hbB, hbf, hbt⟩ ⟨hsA, hsB, hsf, hst⟩ hdis (n + 1) cost f P hpstable runLeaf a r
    ⟨htally, hA, hB, hs, rfl, rfl⟩ hb hs hblank
  change P (foldTuples (n + 1) levels.length
    (fun is t => t + if is.Pairwise (· ≤ ·) then 1 else 0) a) z at hp
  rw [foldTuples_tally] at hp
  exact ⟨z, t, hz, ht, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2,
    fun j hjA hjB hjf hjt => hf j ⟨hjA, hjB, hjf, hjt⟩⟩

/-- Emit the signed value when the stored comparison flags report mismatches. -/
def emitComparedCoefficient {k : ℕ} (positive negative : Fin k) : Program k :=
  .branch (matchFlag positive)
    (.branch (matchFlag negative) (emitLiteral (encodeRat 0)) (emitLiteral (encodeRat (-1))))
    (.branch (matchFlag negative) (emitLiteral (encodeRat 1)) (emitLiteral (encodeRat 0)))

theorem emitComparedCoefficient_executes {k : ℕ} (x : Bits) (positive negative : Fin k)
    (r : Registers k) :
    ∃ t ≤ 10, (emitComparedCoefficient positive negative).Executes x r
      {r with reversed := (encodeRat (matchCoefficient (!(matchFlag positive (r.view x)))
        (!(matchFlag negative (r.view x))))).reverse ++ r.reversed} t := by
  cases hp : matchFlag positive (r.view x) <;> cases hn : matchFlag negative (r.view x)
  · rw [show matchCoefficient (!false) (!false) = 0 by simp [matchCoefficient]]
    exact ⟨1 + (1 + ((encodeRat 0).length + 1)), by decide,
      Program.Executes.no hp (Program.Executes.no hn (emitLiteral_executes x _ r))⟩
  · rw [show matchCoefficient (!false) (!true) = 1 by simp [matchCoefficient]]
    exact ⟨1 + (1 + ((encodeRat 1).length + 1)), by decide,
      Program.Executes.no hp (Program.Executes.yes hn (emitLiteral_executes x _ r))⟩
  · rw [show matchCoefficient (!true) (!false) = -1 by simp [matchCoefficient]]
    exact ⟨1 + (1 + ((encodeRat (-1)).length + 1)), by decide,
      Program.Executes.yes hp (Program.Executes.no hn (emitLiteral_executes x _ r))⟩
  · rw [show matchCoefficient (!true) (!true) = 0 by simp [matchCoefficient]]
    exact ⟨1 + (1 + ((encodeRat 0).length + 1)), by decide,
      Program.Executes.yes hp (Program.Executes.yes hn (emitLiteral_executes x _ r))⟩

end EmitCoefficient
section MatchOccurrences

variable {k : ℕ}

open private putStack putStack_same putStack_other recordFlag recordFlag_executes
  idle idle_executes from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_06_ValidateInput

/-- Each candidate specifies pairs that must agree. One successful candidate
clears the mismatch flag. The candidate list depends only on the fixed degree. -/
def checkMatchings (tmpA tmpB scratch flag : Fin k) : List (List (Fin k × Fin k)) → Program k
  | [] => recordFlag flag (fun _ => true)
  | pairs :: rest =>
    .seq (checkDecreases tmpA tmpB scratch flag pairs)
      (.branch (matchFlag flag) (checkMatchings tmpA tmpB scratch flag rest) idle)

def matchingsCost (L : ℕ) (candidates : List (List (Fin k × Fin k))) : ℕ :=
  (candidates.map fun pairs => pairs.length * (12 * L + 7) + 2).sum + 1

theorem checkMatchings_executes (x : Bits) (tmpA tmpB scratch flag : Fin k)
    (candidates : List (List (Fin k × Fin k))) (vals : Fin k → ℕ) (L : ℕ)
    (hAf : tmpA ≠ flag) (hBf : tmpB ≠ flag)
    (hssA : scratch ≠ tmpA) (hssB : scratch ≠ tmpB) (hssf : scratch ≠ flag)
    (hdist : ∀ ps ∈ candidates, ∀ p ∈ ps, Function.Injective (compareSlots tmpA tmpB scratch flag p))
    (hlim : ∀ ps ∈ candidates, ∀ p ∈ ps, vals p.1 ≤ L ∧ vals p.2 ≤ L)
    (r : Registers k) (hA : r.stack tmpA = []) (hB : r.stack tmpB = [])
    (hs : r.stack scratch = [])
    (hvals : ∀ ps ∈ candidates, ∀ p ∈ ps,
      r.stack p.1 = List.replicate (vals p.1) true ∧
      r.stack p.2 = List.replicate (vals p.2) true) :
    ∃ z t, (checkMatchings tmpA tmpB scratch flag candidates).Executes x r z t ∧
      t ≤ matchingsCost L candidates ∧
      matchFlag flag (z.view x) =
        candidates.all (fun pairs => pairs.any fun p => decide (vals p.1 < vals p.2)) ∧
      z.stack tmpA = [] ∧ z.stack tmpB = [] ∧ z.head = r.head ∧ z.reversed = r.reversed ∧
      ∀ j, j ≠ tmpA → j ≠ tmpB → j ≠ flag → z.stack j = r.stack j := by
  induction candidates generalizing r with
  | nil =>
    let z := putStack r flag (true :: r.stack flag)
    exact ⟨z, 1, recordFlag_executes x flag (fun _ => true) r, by simp [matchingsCost],
      by simp [z, matchFlag, Registers.view], (putStack_other _ _ _ _ hAf).trans hA,
      (putStack_other _ _ _ _ hBf).trans hB, rfl, rfl, fun j _ _ hj => putStack_other _ _ _ _ hj⟩
  | cons pairs rest ih =>
    obtain ⟨s, t, he, ht, hf, hsA, hsB, hh, ho, hk⟩ :=
      checkDecreases_executes x tmpA tmpB scratch flag pairs vals L hAf hBf
        (hdist _ List.mem_cons_self) (hlim _ List.mem_cons_self)
        r hA hB hs (hvals _ List.mem_cons_self)
    cases hc : pairs.any (fun p => decide (vals p.1 < vals p.2)) with
    | false =>
      have htst := hf.trans hc
      refine ⟨s, _, Program.Executes.seq he (Program.Executes.no htst (idle_executes x s)),
        ?_, by simp [htst, hc], hsA, hsB, hh, ho, hk⟩
      simp only [matchingsCost, List.map_cons, List.sum_cons]
      omega
    | true =>
      have hvals' : ∀ ps ∈ rest, ∀ p ∈ ps,
          s.stack p.1 = List.replicate (vals p.1) true ∧
          s.stack p.2 = List.replicate (vals p.2) true := by
        intro ps hps p hp
        have him := hdist ps (List.mem_cons_of_mem _ hps) p hp
        have hn (i j : Fin 6) (h : i ≠ j) : compareSlots tmpA tmpB scratch flag p i ≠
            compareSlots tmpA tmpB scratch flag p j := him.ne h
        obtain ⟨h₁, h₂⟩ := hvals ps (List.mem_cons_of_mem _ hps) p hp
        exact ⟨(hk _ (hn 0 2 (by decide)) (hn 0 3 (by decide)) (hn 0 5 (by decide))).trans h₁,
          (hk _ (hn 1 2 (by decide)) (hn 1 3 (by decide)) (hn 1 5 (by decide))).trans h₂⟩
      obtain ⟨z, u, hz, hu, hflag, hzA, hzB, hzh, hzo, hkeep⟩ := ih
        (fun ps hps => hdist ps (List.mem_cons_of_mem _ hps))
        (fun ps hps => hlim ps (List.mem_cons_of_mem _ hps))
        s hsA hsB ((hk scratch hssA hssB hssf).trans hs) hvals'
      refine ⟨z, _, Program.Executes.seq he (Program.Executes.yes (hf.trans hc) hz), ?_,
        by simpa [hc] using hflag, hzA, hzB, hzh.trans hh, hzo.trans ho, ?_⟩
      · simp only [matchingsCost, List.map_cons, List.sum_cons] at hu ⊢
        omega
      · intro j hjA hjB hjf
        exact (hkeep j hjA hjB hjf).trans (hk j hjA hjB hjf)

def matchingPairs (left right : List (Fin k)) : List (Fin k × Fin k) :=
  (left.zip right).flatMap fun (i, j) => [(i, j), (j, i)]

def matchCandidates (left right : List (Fin k)) : List (List (Fin k × Fin k)) :=
  right.permutations.map (matchingPairs left)

theorem matchingPairs_eq_false (vals : Fin k → ℕ) (left right : List (Fin k))
    (hlen : left.length = right.length) :
    (matchingPairs left right).any (fun p => decide (vals p.1 < vals p.2)) = false ↔
      left.map vals = right.map vals := by
  induction left generalizing right with
  | nil =>
    have hr : right = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen.symm)
    simp [hr, matchingPairs]
  | cons i is ih =>
    cases right with
    | nil => simp at hlen
    | cons j js =>
      have h := ih js (by simpa using hlen)
      simp only [matchingPairs, List.zip_cons_cons, List.flatMap_cons, List.any_append,
        List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff, decide_eq_false_iff_not,
        not_lt, List.map_cons, List.cons.injEq] at h ⊢
      exact and_congr (show vals j ≤ vals i ∧ vals i ≤ vals j ↔ vals i = vals j from
        ⟨fun h => Nat.le_antisymm h.2 h.1, fun h => by simp [h]⟩) h

theorem matchCandidates_success_iff (vals : Fin k → ℕ) (left right : List (Fin k))
    (hlen : left.length = right.length) :
    (matchCandidates left right).all (fun pairs => pairs.any fun p => decide (vals p.1 < vals p.2)) = false ↔
      (left.map vals).Perm (right.map vals) := by
  rw [← List.mem_permutations, ← List.map_permutations]
  simp only [matchCandidates, List.all_eq_false, List.mem_map, Bool.not_eq_true]
  constructor
  · rintro ⟨_, ⟨order, horder, rfl⟩, hmatch⟩
    exact ⟨order, horder, ((matchingPairs_eq_false vals left order
      (hlen.trans (List.perm_of_mem_permutations horder).length_eq.symm)).1 hmatch).symm⟩
  · rintro ⟨order, horder, hmatch⟩
    exact ⟨matchingPairs left order, ⟨order, horder, rfl⟩,
      (matchingPairs_eq_false vals left order
        (hlen.trans (List.perm_of_mem_permutations horder).length_eq.symm)).2 hmatch.symm⟩

private theorem storedIndices_lengths (r : Registers k) (slots : List (Fin k)) (is : List ℕ)
    (h : storedIndices r slots is) :
    (slots.map fun j => (r.stack j).length) =
      is.map Nat.succ ++ List.replicate (slots.length - is.length) 0 := by
  have hh := congrArg (List.map List.length) h.2
  simpa only [List.map_append, List.map_map, List.map_replicate, DenseReadWord.indexCode, List.length_replicate,
    List.length_nil, Function.comp_def, Nat.succ_eq_add_one] using hh

theorem storedIndices_perm_iff (r : Registers k) (left right : List (Fin k)) (u v : List ℕ)
    (hl : storedIndices r left u) (hr : storedIndices r right v)
    (hlen : left.length = right.length) :
    ((left.map fun j => (r.stack j).length).Perm (right.map fun j => (r.stack j).length)) ↔
      u.Perm v := by
  rw [storedIndices_lengths r left u hl, storedIndices_lengths r right v hr]
  let unmark : ℕ → Option ℕ := fun n => match n with | 0 => none | m + 1 => some m
  constructor
  · intro h
    simpa [unmark, List.filterMap_append, List.filterMap_map, Function.comp_def] using
      h.filterMap unmark
  · intro h
    rw [hlen, h.length_eq]
    exact (h.map Nat.succ).append_right _

private theorem storedIndices_slot {r : Registers k} {slots : List (Fin k)} {is : List ℕ}
    (h : storedIndices r slots is) {j : Fin k} (hj : j ∈ slots) (L : ℕ) (hL : ∀ i ∈ is, i ≤ L) :
    (r.stack j).length ≤ L + 1 ∧ r.stack j = List.replicate (r.stack j).length true := by
  have hx := List.mem_map_of_mem (f := r.stack) hj
  rw [h.2, List.mem_append] at hx
  rcases hx with hx | hx
  · obtain ⟨a, ha, he⟩ := List.mem_map.mp hx
    rw [← he]
    exact ⟨by simpa [DenseReadWord.indexCode] using Nat.succ_le_succ (hL a ha), by simp [DenseReadWord.indexCode]⟩
  · have he : r.stack j = [] := List.eq_of_mem_replicate hx
    simp [he]

private theorem matchingPairs_mem {left right : List (Fin k)} {p : Fin k × Fin k}
    (hp : p ∈ matchingPairs left right) :
    (p.1 ∈ left ∧ p.2 ∈ right) ∨ (p.2 ∈ left ∧ p.1 ∈ right) := by
  obtain ⟨⟨i, j⟩, hij, hp⟩ := List.mem_flatMap.mp hp
  have h := List.of_mem_zip hij
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact Or.inl h
  · exact Or.inr h

def compareStored (tmpA tmpB scratch flag : Fin k) (left right : List (Fin k)) : Program k :=
  checkMatchings tmpA tmpB scratch flag (matchCandidates left right)

theorem compareStored_executes (x : Bits) (tmpA tmpB scratch flag : Fin k)
    (left right : List (Fin k)) (u v : List ℕ) (L : ℕ) (r : Registers k)
    (hlen : left.length = right.length) (hl : storedIndices r left u) (hr : storedIndices r right v)
    (hLu : ∀ i ∈ u, i ≤ L) (hLv : ∀ i ∈ v, i ≤ L)
    (hAf : tmpA ≠ flag) (hBf : tmpB ≠ flag)
    (hssA : scratch ≠ tmpA) (hssB : scratch ≠ tmpB) (hssf : scratch ≠ flag)
    (hdist : ∀ pairs ∈ matchCandidates left right, ∀ p ∈ pairs,
      Function.Injective (compareSlots tmpA tmpB scratch flag p))
    (hA : r.stack tmpA = []) (hB : r.stack tmpB = []) (hs : r.stack scratch = []) :
    ∃ z t, (compareStored tmpA tmpB scratch flag left right).Executes x r z t ∧
      t ≤ matchingsCost (L + 1) (matchCandidates left right) ∧
      (matchFlag flag (z.view x) = false ↔ u.Perm v) ∧
      z.stack tmpA = [] ∧ z.stack tmpB = [] ∧ z.head = r.head ∧ z.reversed = r.reversed ∧
      ∀ j, j ≠ tmpA → j ≠ tmpB → j ≠ flag → z.stack j = r.stack j := by
  let vals (j : Fin k) := (r.stack j).length
  have hslots : ∀ pairs ∈ matchCandidates left right, ∀ p ∈ pairs,
      (vals p.1 ≤ L + 1 ∧ r.stack p.1 = List.replicate (vals p.1) true) ∧
      (vals p.2 ≤ L + 1 ∧ r.stack p.2 = List.replicate (vals p.2) true) := by
    intro pairs hpairs p hp
    obtain ⟨order, horder, rfl⟩ := List.mem_map.mp hpairs
    have hperm := List.perm_of_mem_permutations horder
    rcases matchingPairs_mem hp with h | h
    · exact ⟨storedIndices_slot hl h.1 L hLu, storedIndices_slot hr (hperm.mem_iff.mp h.2) L hLv⟩
    · exact ⟨storedIndices_slot hr (hperm.mem_iff.mp h.2) L hLv, storedIndices_slot hl h.1 L hLu⟩
  obtain ⟨z, t, he, ht, hflag, hzA, hzB, hhead, hout, hkeep⟩ :=
    checkMatchings_executes x tmpA tmpB scratch flag (matchCandidates left right) vals (L + 1)
      hAf hBf hssA hssB hssf hdist (fun pairs hp p h => ⟨(hslots pairs hp p h).1.1,
        (hslots pairs hp p h).2.1⟩) r hA hB hs (fun pairs hp p h => ⟨(hslots pairs hp p h).1.2,
        (hslots pairs hp p h).2.2⟩)
  exact ⟨z, t, he, ht, (Iff.of_eq (congrArg (· = false) hflag)).trans
    ((matchCandidates_success_iff vals left right hlen).trans (storedIndices_perm_iff r left right u v hl hr hlen)),
    hzA, hzB, hhead, hout, hkeep⟩

end MatchOccurrences
section TupleStorage

variable {k : ℕ}

open private idle idle_executes
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_06_ValidateInput

/-- Insert exactly the real (non-padding) digits into an occurrence bank. -/
def storeTuple (arity tmpA tmpB scratch flag : Fin k) (bank : List (Fin k)) :
    List (Fin k) → Program k
  | [] => idle
  | i :: is =>
    .seq (compareDigits (compareSlots tmpA tmpB scratch flag (i, arity)))
      (.seq (.branch (matchFlag flag) (insertIndex i scratch flag bank) idle)
        (storeTuple arity tmpA tmpB scratch flag bank is))

theorem storeTuple_executes (x : Bits) (arity tmpA tmpB scratch flag : Fin k)
    (bank digits : List (Fin k)) (vals : Fin k → ℕ) (n : ℕ) (r : Registers k) (us : List ℕ)
    (hbank : bank.Nodup) (hns : scratch ∉ bank) (hnf : flag ∉ bank)
    (hdis : ∀ i ∈ digits, i ∉ bank ∧
      Function.Injective (compareSlots tmpA tmpB scratch flag (i, arity)))
    (haBank : arity ∉ bank) (hABank : tmpA ∉ bank) (hBBank : tmpB ∉ bank)
    (ha : r.stack arity = List.replicate n true)
    (hA : r.stack tmpA = []) (hB : r.stack tmpB = []) (hs : r.stack scratch = [])
    (hvals : ∀ i ∈ digits, r.stack i = List.replicate (vals i) true ∧ vals i ≤ n)
    (hstore : storedIndices r bank us) (hspace : us.length + digits.length ≤ bank.length) :
    ∃ z t, (storeTuple arity tmpA tmpB scratch flag bank digits).Executes x r z t ∧
      t ≤ digits.length * (16 * n + bank.length + 12) + 1 ∧
      storedIndices z bank
        (us ++ ((digits.map vals).filter fun i => decide (i < n))) ∧
      z.stack tmpA = [] ∧ z.stack tmpB = [] ∧ z.head = r.head ∧ z.reversed = r.reversed ∧
      ∀ j, j ∉ bank → j ≠ tmpA → j ≠ tmpB → j ≠ flag → z.stack j = r.stack j := by
  induction digits generalizing r us with
  | nil =>
    exact ⟨r, 1, idle_executes x r, by simp, by simpa using hstore, hA, hB,
      rfl, rfl, fun _ _ _ _ _ => rfl⟩
  | cons i is ih =>
    obtain ⟨hib, hiinj⟩ := hdis i List.mem_cons_self
    have hn (a b : Fin 6) (h : a ≠ b) :
        compareSlots tmpA tmpB scratch flag (i, arity) a ≠
        compareSlots tmpA tmpB scratch flag (i, arity) b := hiinj.ne h
    obtain ⟨hidr, hil⟩ := hvals i List.mem_cons_self
    obtain ⟨s, t, ht, htime, hflag, hsA, hsB, hhead, hout, hkeep⟩ :=
      compareDigits_executes x (compareSlots tmpA tmpB scratch flag (i, arity)) hiinj r
        (vals i) n hidr ha hA hB hs
    change matchFlag flag (s.view x) = decide (vals i < n) at hflag
    have hsS : s.stack scratch = [] :=
      (hkeep _ (hn 4 2 (by decide)) (hn 4 3 (by decide)) (hn 4 5 (by decide))).trans hs
    have hsi : s.stack i = List.replicate (vals i) true :=
      (hkeep _ (hn 0 2 (by decide)) (hn 0 3 (by decide)) (hn 0 5 (by decide))).trans hidr
    have hsa : s.stack arity = List.replicate n true :=
      (hkeep _ (hn 1 2 (by decide)) (hn 1 3 (by decide)) (hn 1 5 (by decide))).trans ha
    have hsst : storedIndices s bank us := by
      refine ⟨hstore.1, ?_⟩
      rw [map_stack_eq_of_eqOn (fun j hj =>
        hkeep j (show j ≠ tmpA from fun h => hABank (h ▸ hj))
          (show j ≠ tmpB from fun h => hBBank (h ▸ hj)) (show j ≠ flag from fun h => hnf (h ▸ hj)))]
      exact hstore.2
    let next := if vals i < n then us ++ [vals i] else us
    have hbranch : ∃ q t, (Program.branch (matchFlag flag) (insertIndex i scratch flag bank) idle).Executes x s q t ∧
        t ≤ bank.length + 4 * n + 5 ∧ storedIndices q bank next ∧
        q.head = s.head ∧ q.reversed = s.reversed ∧
        ∀ j, j ∉ bank → j ≠ flag → q.stack j = s.stack j := by
      by_cases h : vals i < n
      · obtain ⟨q, t, hq, hqt, hqst, hqh, hqo, hqk⟩ :=
          insertIndex_executes x i scratch flag bank hbank hib hns hnf (hn 0 4 (by decide))
            s (vals i) us hsi hsS hsst
        have hroom : us.length < bank.length := by simp only [List.length_cons] at hspace; omega
        simp only [hroom, ite_true] at hqst
        exact ⟨q, _, Program.Executes.yes (by simp [hflag, h]) hq, by omega,
          by simpa [next, h] using hqst.1, hqh, hqo, hqk⟩
      · exact ⟨s, 2, Program.Executes.no (by simp [hflag, h]) (idle_executes x s), by omega,
          by simpa [next, h] using hsst, rfl, rfl, fun _ _ _ => rfl⟩
    obtain ⟨q, u, hq, hu, hqst, hqh, hqo, hqk⟩ := hbranch
    have hi' : ∀ j ∈ is, j ∉ bank ∧
        Function.Injective (compareSlots tmpA tmpB scratch flag (j, arity)) :=
      fun j hj => hdis j (List.mem_cons_of_mem _ hj)
    have hqv : ∀ j ∈ is, q.stack j = List.replicate (vals j) true ∧ vals j ≤ n := by
      intro j hj
      obtain ⟨hb, hjinj⟩ := hi' j hj
      have h₁ : j ≠ tmpA := hjinj.ne (show (0 : Fin 6) ≠ 2 by decide)
      have h₂ : j ≠ tmpB := hjinj.ne (show (0 : Fin 6) ≠ 3 by decide)
      have h₃ : j ≠ flag := hjinj.ne (show (0 : Fin 6) ≠ 5 by decide)
      rw [hqk _ hb h₃, hkeep _ h₁ h₂ h₃]
      exact hvals j (List.mem_cons_of_mem _ hj)
    have hqspace : next.length + is.length ≤ bank.length := by
      simp only [List.length_cons] at hspace
      by_cases h : vals i < n <;> simp [next, h] <;> omega
    obtain ⟨z, v, hz, hv, hzst, hzA, hzB, hzh, hzo, hzk⟩ :=
      ih q next hi' ((hqk _ haBank (hn 1 5 (by decide))).trans hsa)
        ((hqk _ hABank (hn 2 5 (by decide))).trans hsA)
        ((hqk _ hBBank (hn 3 5 (by decide))).trans hsB)
        ((hqk _ hns (hn 4 5 (by decide))).trans hsS) hqv hqst hqspace
    refine ⟨z, _, Program.Executes.seq ht (Program.Executes.seq hq hz), ?_, ?_,
      hzA, hzB, hzh.trans (hqh.trans hhead), hzo.trans (hqo.trans hout), ?_⟩
    · rw [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
    · by_cases h : vals i < n <;> simpa [next, h, List.append_assoc] using hzst
    · intro j hj hjA hjB hjf
      exact (hzk _ hj hjA hjB hjf).trans ((hqk _ hj hjf).trans (hkeep _ hjA hjB hjf))

end TupleStorage
section CompareAndEmit

variable {k : ℕ}

def compareAndEmit (ctl : Fin 5 → Fin k) (tuple left right : List (Fin k)) : Program k :=
  .seq (compareStored (ctl 0) (ctl 1) (ctl 2) (ctl 3) tuple left)
    (.seq (compareStored (ctl 0) (ctl 1) (ctl 2) (ctl 4) tuple right)
      (emitComparedCoefficient (ctl 3) (ctl 4)))

theorem compareAndEmit_executes {n : ℕ} (x : Bits) (ctl : Fin 5 → Fin k)
    (hinj : Function.Injective ctl) (tuple left right : List (Fin k)) (r : Registers k)
    (w u v : WordData n) (hl : tuple.length = left.length) (hr : tuple.length = right.length)
    (htuple : storedIndices r tuple ((occurrences w).map Fin.val))
    (hleft : storedIndices r left ((occurrences u).map Fin.val))
    (hright : storedIndices r right ((occurrences v).map Fin.val))
    (hdis : ∀ j, ctl j ∉ tuple ∧ ctl j ∉ left ∧ ctl j ∉ right)
    (hinjL : ∀ pairs ∈ matchCandidates tuple left, ∀ p ∈ pairs,
      Function.Injective (compareSlots (ctl 0) (ctl 1) (ctl 2) (ctl 3) p))
    (hinjR : ∀ pairs ∈ matchCandidates tuple right, ∀ p ∈ pairs,
      Function.Injective (compareSlots (ctl 0) (ctl 1) (ctl 2) (ctl 4) p))
    (hA : r.stack (ctl 0) = []) (hB : r.stack (ctl 1) = []) (hs : r.stack (ctl 2) = []) :
    ∃ z t, (compareAndEmit ctl tuple left right).Executes x r z t ∧
      t ≤ matchingsCost (n + 1) (matchCandidates tuple left) +
        matchingsCost (n + 1) (matchCandidates tuple right) + 10 ∧
      z.stack (ctl 0) = [] ∧ z.stack (ctl 1) = [] ∧ z.head = r.head ∧
      z.reversed = (encodeRat (coefficient u v w)).reverse ++ r.reversed ∧
      ∀ j, j ≠ ctl 0 → j ≠ ctl 1 → j ≠ ctl 3 → j ≠ ctl 4 → z.stack j = r.stack j := by
  have hn {a b : Fin 5} (h : a ≠ b) : ctl a ≠ ctl b := hinj.ne h
  have hlim (a : WordData n) (i) (hi : i ∈ (occurrences a).map Fin.val) : i ≤ n := by
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
    exact j.isLt.le
  obtain ⟨s, t, he, ht, hf, hsA, hsB, hhead, hout, hk⟩ :=
    compareStored_executes x (ctl 0) (ctl 1) (ctl 2) (ctl 3) tuple left _ _ n r hl htuple hleft
      (hlim w) (hlim u) (hn (by decide)) (hn (by decide)) (hn (by decide)) (hn (by decide))
      (hn (by decide)) hinjL hA hB hs
  have hst : storedIndices s tuple ((occurrences w).map Fin.val) :=
    ⟨htuple.1, (map_stack_eq_of_eqOn (fun j hj =>
      hk j (fun h => (hdis 0).1 (h ▸ hj)) (fun h => (hdis 1).1 (h ▸ hj))
        (fun h => (hdis 3).1 (h ▸ hj)))).trans htuple.2⟩
  have hsr : storedIndices s right ((occurrences v).map Fin.val) :=
    ⟨hright.1, (map_stack_eq_of_eqOn (fun j hj =>
      hk j (fun h => (hdis 0).2.2 (h ▸ hj)) (fun h => (hdis 1).2.2 (h ▸ hj))
        (fun h => (hdis 3).2.2 (h ▸ hj)))).trans hright.2⟩
  have hsS : s.stack (ctl 2) = [] :=
    (hk _ (hn (by decide)) (hn (by decide)) (hn (by decide))).trans hs
  obtain ⟨q, j, hq, hj, hqf, hqA, hqB, hqhead, hqout, hqk⟩ :=
    compareStored_executes x (ctl 0) (ctl 1) (ctl 2) (ctl 4) tuple right _ _ n s hr hst hsr
      (hlim w) (hlim v) (hn (by decide)) (hn (by decide)) (hn (by decide)) (hn (by decide))
      (hn (by decide)) hinjR hsA hsB hsS
  have hqpos : matchFlag (ctl 3) (q.view x) = matchFlag (ctl 3) (s.view x) := by
    have hk₃ := hqk (ctl 3) (hn (by decide)) (hn (by decide)) (hn (by decide))
    simp [matchFlag, Registers.view, hk₃]
  have hpos : (!(matchFlag (ctl 3) (q.view x))) = sameWord u w := by
    rw [hqpos]
    apply Bool.eq_iff_iff.mpr
    rw [Bool.not_eq_true', hf, sameWord_iff_occurrences_perm]
    exact ⟨List.Perm.symm, List.Perm.symm⟩
  have hneg : (!(matchFlag (ctl 4) (q.view x))) = sameWord v w := by
    apply Bool.eq_iff_iff.mpr
    rw [Bool.not_eq_true', hqf, sameWord_iff_occurrences_perm]
    exact ⟨List.Perm.symm, List.Perm.symm⟩
  obtain ⟨e, het, hemit⟩ := emitComparedCoefficient_executes x (ctl 3) (ctl 4) q
  rw [hpos, hneg] at hemit
  refine ⟨_, _, Program.Executes.seq he (Program.Executes.seq hq hemit), by omega, hqA, hqB,
    hqhead.trans hhead, ?_, ?_⟩
  · simp only [coefficient, matchCoefficient, hqout, hout]
  · intro i hiA hiB hiP hiN
    exact (hqk i hiA hiB hiN).trans (hk i hiA hiB hiP)

/-- Clear a fixed list of stacks without changing any other stack or the head. -/
def clearBank : List (Fin k) → Program k
  | [] => (scanEdit fun _ => .keep)
  | j :: js => .seq (clearStack j) (clearBank js)

open private putStack putStack_same putStack_other idle_executes
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_06_ValidateInput

theorem clearBank_executes (x : Bits) (bank : List (Fin k)) (r : Registers k) (L : ℕ)
    (hlen : ∀ j ∈ bank, (r.stack j).length ≤ L) :
    ∃ z t, (clearBank bank).Executes x r z t ∧ t ≤ bank.length * (2 * L + 1) + 1 ∧
      (∀ j ∈ bank, z.stack j = []) ∧ z.head = r.head ∧ z.reversed = r.reversed ∧
      ∀ j ∉ bank, z.stack j = r.stack j := by
  induction bank generalizing r with
  | nil =>
    exact ⟨r, 1, idle_executes x r, by simp, by simp, rfl, rfl, fun _ _ => rfl⟩
  | cons p ps ih =>
    let s := putStack r p []
    have he := clearStack_executes x r p
    have hs (j) (hj : j ∈ ps) : (s.stack j).length ≤ L := by
      by_cases h : j = p
      · subst j
        simp [s]
      · rw [putStack_other _ _ _ _ h]
        exact hlen j (List.mem_cons_of_mem _ hj)
    obtain ⟨z, t, hz, ht, hz0, hzhead, hzout, hzk⟩ := ih s hs
    refine ⟨z, _, Program.Executes.seq he hz, ?_, ?_, hzhead, hzout, ?_⟩
    · have hp := hlen p List.mem_cons_self
      rw [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · by_cases h : j ∈ ps
        · exact hz0 _ h
        · exact (hzk _ h).trans (putStack_same _ _ _)
      · exact hz0 j hj
    · intro j hj
      rw [hzk j (fun h => hj (List.mem_cons_of_mem _ h)),
        putStack_other _ _ _ _ (fun h => hj (by simp [h]))]

end CompareAndEmit
private def unpadValues (n : ℕ) (digits : List ℕ) : WordData n :=
  digits.filterMap fun i => if h : i < n then some (⟨i, h⟩, 1) else none

private theorem unpadValues_eq (n : ℕ) (digits : List (Fin (n + 1))) :
    unpadValues n (digits.map Fin.val) = unpad digits := by
  simp only [unpadValues, unpad, List.filterMap_map, Function.comp_def]

/-- A visit emits exactly one framed coefficient for a nondecreasing tuple. -/
def coefficientBits {n : ℕ} (u v : WordData n) (digits : List ℕ) : Bits :=
  if digits.Pairwise (· ≤ ·) then encodeRat (coefficient u v (unpadValues n digits)) else []

private theorem foldl_emit {α : Type} (f : α → Bits) (ls : List α) (out : Bits) :
    ls.foldl (fun out a => (f a).reverse ++ out) out = (ls.flatMap f).reverse ++ out := by
  induction ls generalizing out with
  | nil => rfl
  | cons a ls ih =>
    simp [List.flatMap_cons, List.reverse_append, List.append_assoc, ih]

theorem foldTuples_coefficients {n : ℕ} (u v : WordData n) (m : ℕ) (out : Bits) :
    foldTuples (n + 1) m (fun is acc => (coefficientBits u v is).reverse ++ acc) out =
      ((denseDifference m u v).flatMap encodeRat).reverse ++ out := by
  rw [foldTuples_eq_foldl, foldl_emit, denseDifference, denseWords_eq_map_unpad,
    List.map_map, List.flatMap_map]
  congr 2
  generalize tuples n m = ts
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have hp : (t.map Fin.val).Pairwise (· ≤ ·) ↔ t.Pairwise (· ≤ ·) := by
      rw [List.pairwise_map]
      rfl
    have hb : coefficientBits u v (t.map Fin.val) =
        if t.Pairwise (· ≤ ·) then encodeRat (coefficient u v (unpad t)) else [] := by
      simp [coefficientBits, hp, unpadValues_eq]
    by_cases h : t.Pairwise (· ≤ ·) <;>
      simp [List.flatMap_cons, hb, h, ih]


section CoefficientLeaf

open private idle idle_executes from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_06_ValidateInput

variable {k : ℕ}

/-- Control slots hold comparison scratch, three flags, and the unary arity.
The occurrence banks and digit slots occupy disjoint work stacks. -/
structure LeafLayout (ctl : Fin 7 → Fin k) (digits tuple left right : List (Fin k)) : Prop where
  ctlInj : Function.Injective ctl
  digitsNodup : digits.Nodup
  tupleNodup : tuple.Nodup
  controls : ∀ i, ctl i ∉ digits ++ tuple ++ left ++ right
  digitTuple : List.Disjoint digits tuple
  tupleLeft : List.Disjoint tuple left
  tupleRight : List.Disjoint tuple right
  tupleLength : tuple.length = digits.length
  leftLength : tuple.length = left.length
  rightLength : tuple.length = right.length

private def coefficientControls (ctl : Fin 7 → Fin k) : Fin 5 → Fin k :=
  fun i => ctl (i.castLE (by decide))

private theorem compareSlots_inj (ctl : Fin 7 → Fin k) (hinj : Function.Injective ctl)
    (flag : Fin 7) (h0 : flag ≠ 0) (h1 : flag ≠ 1) (h2 : flag ≠ 2)
    (p : Fin k × Fin k) (hne : p.1 ≠ p.2)
    (ha : ∀ j ∈ ([0, 1, 2, flag] : List (Fin 7)), p.1 ≠ ctl j)
    (hb : ∀ j ∈ ([0, 1, 2, flag] : List (Fin 7)), p.2 ≠ ctl j) :
    Function.Injective (compareSlots (ctl 0) (ctl 1) (ctl 2) (ctl flag) p) := by
  have ht : ([0, 1, 2, flag] : List (Fin 7)).Nodup := by
    simp [h0.symm, h1.symm, h2.symm]
  have hh : ([p.1, p.2] ++ ([0, 1, 2, flag] : List (Fin 7)).map ctl).Nodup := by
    refine List.nodup_append.mpr ⟨by simp [hne], ht.map hinj, ?_⟩
    intro a h b hb'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact ha _ hj
    · exact hb _ hj
  change ((List.finRange 6).map (compareSlots (ctl 0) (ctl 1) (ctl 2) (ctl flag) p)).Nodup at hh
  intro a b h
  exact (List.nodup_map_iff_inj_on (List.nodup_finRange 6)).mp hh _ (List.mem_finRange _) _
    (List.mem_finRange _) h

private theorem orderChecks_ne {digits : List (Fin k)} (hd : digits.Nodup)
    {p : Fin k × Fin k} (hp : p ∈ orderChecks digits) : p.1 ≠ p.2 := by
  induction digits with
  | nil => simp [orderChecks] at hp
  | cons i is ih =>
    rw [orderChecks, List.mem_append] at hp
    rcases hp with hp | hp
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
      exact show j ≠ i from fun h => (List.nodup_cons.mp hd).1 (h ▸ hj)
    · exact ih (List.nodup_cons.mp hd).2 hp

private theorem matchCandidates_inj (ctl : Fin 7 → Fin k) (hinj : Function.Injective ctl)
    (flag : Fin 7) (h0 : flag ≠ 0) (h1 : flag ≠ 1) (h2 : flag ≠ 2)
    (tuple data : List (Fin k)) (hdis : List.Disjoint tuple data)
    (hctl : ∀ j, ctl j ∉ tuple ∧ ctl j ∉ data) :
    ∀ pairs ∈ matchCandidates tuple data, ∀ p ∈ pairs,
      Function.Injective (compareSlots (ctl 0) (ctl 1) (ctl 2) (ctl flag) p) := by
  intro pairs hpairs p hp
  obtain ⟨order, horder, rfl⟩ := List.mem_map.mp hpairs
  have pm := List.perm_of_mem_permutations horder
  rcases matchingPairs_mem hp with h | h
  · have hright : p.2 ∈ data := pm.mem_iff.mp h.2
    exact compareSlots_inj ctl hinj flag h0 h1 h2 p
      (fun he : p.1 = p.2 => List.disjoint_left.mp hdis h.1 (he.symm ▸ hright))
      (fun j _ e => (hctl j).1 (e ▸ h.1)) (fun j _ e => (hctl j).2 (e ▸ hright))
  · have hright : p.1 ∈ data := pm.mem_iff.mp h.2
    exact compareSlots_inj ctl hinj flag h0 h1 h2 p
      (fun he : p.1 = p.2 => List.disjoint_left.mp hdis h.1 (he ▸ hright))
      (fun j _ e => (hctl j).2 (e ▸ hright)) (fun j _ e => (hctl j).1 (e ▸ h.1))

def leafFrame (ctl : Fin 7 → Fin k) (tuple : List (Fin k)) (j : Fin k) : Prop :=
  j ∉ tuple ∧ j ≠ ctl 0 ∧ j ≠ ctl 1 ∧ j ≠ ctl 3 ∧ j ≠ ctl 4 ∧ j ≠ ctl 5

def emitLeaf (ctl : Fin 7 → Fin k) (digits tuple left right : List (Fin k)) : Program k :=
  .seq (checkDecreases (ctl 0) (ctl 1) (ctl 2) (ctl 5) (orderChecks digits))
    (.branch (matchFlag (ctl 5)) idle
      (.seq (storeTuple (ctl 6) (ctl 0) (ctl 1) (ctl 2) (ctl 5) tuple digits)
        (.seq (compareAndEmit (coefficientControls ctl) tuple left right) (clearBank tuple))))

def leafCost (digits tuple left right : List (Fin k)) (n : ℕ) : ℕ :=
  (orderChecks digits).length * (12 * n + 7) +
    digits.length * (16 * n + tuple.length + 12) +
    matchingsCost (n + 1) (matchCandidates tuple left) +
    matchingsCost (n + 1) (matchCandidates tuple right) +
    tuple.length * (2 * (n + 1) + 1) + 14

private theorem unpadValues_occurrences (n : ℕ) (is : List ℕ) :
    (occurrences (unpadValues n is)).map Fin.val = is.filter fun i => decide (i < n) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    by_cases h : i < n
    · have hh : unpadValues n (i :: is) = (⟨i, h⟩, 1) :: unpadValues n is := by
        simp [unpadValues, h]
      rw [hh]
      change i :: (occurrences (unpadValues n is)).map Fin.val = _
      simp [h, ih]
    · have hh : unpadValues n (i :: is) = unpadValues n is := by simp [unpadValues, h]
      simp [hh, ih, h]

theorem emitLeaf_executes {n : ℕ} (x : Bits) (ctl : Fin 7 → Fin k)
    (digits tuple left right : List (Fin k)) (layout : LeafLayout ctl digits tuple left right)
    (r : Registers k) (u v : WordData n) (vals : Fin k → ℕ)
    (hvals : ∀ i ∈ digits, r.stack i = List.replicate (vals i) true ∧ vals i ≤ n)
    (htuple : ∀ j ∈ tuple, r.stack j = [])
    (hleft : storedIndices r left ((occurrences u).map Fin.val))
    (hright : storedIndices r right ((occurrences v).map Fin.val))
    (hA : r.stack (ctl 0) = []) (hB : r.stack (ctl 1) = []) (hs : r.stack (ctl 2) = [])
    (hn : r.stack (ctl 6) = List.replicate n true) :
    ∃ z t, (emitLeaf ctl digits tuple left right).Executes x r z t ∧
      t ≤ leafCost digits tuple left right n ∧
      (∀ j ∈ tuple, z.stack j = []) ∧ z.stack (ctl 0) = [] ∧ z.stack (ctl 1) = [] ∧
      z.head = r.head ∧
      z.reversed = (coefficientBits u v (digits.map vals)).reverse ++ r.reversed ∧
      ∀ j, leafFrame ctl tuple j → z.stack j = r.stack j := by
  have hneq {a b : Fin 7} (h : a ≠ b) : ctl a ≠ ctl b := layout.ctlInj.ne h
  have hdis (i : Fin 7) : ctl i ∉ digits ∧ ctl i ∉ tuple ∧ ctl i ∉ left ∧ ctl i ∉ right := by
    simpa [List.mem_append, not_or, and_assoc] using layout.controls i
  have houtside {j} (hj : j ∈ digits ++ left ++ right) (i : Fin 7) : j ≠ ctl i := by
    intro h
    subst j
    simp only [List.mem_append] at hj
    rcases hj with (hd | hl) | hr
    · exact (hdis i).1 hd
    · exact (hdis i).2.2.1 hl
    · exact (hdis i).2.2.2 hr
  have hcheck : ∀ p ∈ orderChecks digits,
      Function.Injective (compareSlots (ctl 0) (ctl 1) (ctl 2) (ctl 5) p) := by
    intro p hp
    obtain ⟨h₁, h₂⟩ := orderChecks_mem hp
    exact compareSlots_inj ctl layout.ctlInj 5 (by decide) (by decide) (by decide) p
      (orderChecks_ne layout.digitsNodup hp) (fun i _ h => (hdis i).1 (h ▸ h₁))
      (fun i _ h => (hdis i).1 (h ▸ h₂))
  obtain ⟨s, a, ha, hat, haf, hsA, hsB, hsh, hso, hsk⟩ :=
    checkDecreases_executes x (ctl 0) (ctl 1) (ctl 2) (ctl 5) (orderChecks digits) vals n
      (hneq (by decide)) (hneq (by decide)) hcheck
      (fun p hp => let h := orderChecks_mem hp; ⟨(hvals _ h.1).2, (hvals _ h.2).2⟩)
      r hA hB hs (fun p hp => let h := orderChecks_mem hp; ⟨(hvals _ h.1).1, (hvals _ h.2).1⟩)
  have hsorted : matchFlag (ctl 5) (s.view x) = false ↔ (digits.map vals).Pairwise (· ≤ ·) := by
    rw [haf, orderChecks_eq_false]
  by_cases hp : (digits.map vals).Pairwise (· ≤ ·)
  · have hskkeep (j) (h : j ∈ digits ++ left ++ right) : s.stack j = r.stack j :=
      hsk j (houtside h 0) (houtside h 1) (houtside h 5)
    have hblankS : ∀ j ∈ tuple, s.stack j = [] := by
      intro j hj
      exact (hsk j (show j ≠ ctl 0 from fun h => (hdis 0).2.1 (h ▸ hj)) (show j ≠ ctl 1 from fun h => (hdis 1).2.1 (h ▸ hj))
        (fun h => (hdis 5).2.1 (h ▸ hj))).trans (htuple j hj)
    have hstore : ∀ j ∈ digits, j ∉ tuple ∧
        Function.Injective (compareSlots (ctl 0) (ctl 1) (ctl 2) (ctl 5) (j, ctl 6)) := by
      intro j hj
      refine ⟨fun h => List.disjoint_left.mp layout.digitTuple hj h, ?_⟩
      apply compareSlots_inj ctl layout.ctlInj 5 (by decide) (by decide) (by decide)
      · exact show j ≠ ctl 6 from fun h => (hdis 6).1 (h ▸ hj)
      · exact fun i _ h => (hdis i).1 (h ▸ hj)
      · intro i hi
        apply hneq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl <;> decide
    have hsS : s.stack (ctl 2) = [] :=
      (hsk _ (hneq (by decide)) (hneq (by decide)) (hneq (by decide))).trans hs
    have hsn : s.stack (ctl 6) = List.replicate n true :=
      (hsk _ (hneq (by decide)) (hneq (by decide)) (hneq (by decide))).trans hn
    obtain ⟨q, b, hb, hbt, hqt, hqA, hqB, hqh, hqo, hqk⟩ :=
      storeTuple_executes x (ctl 6) (ctl 0) (ctl 1) (ctl 2) (ctl 5) tuple digits vals n s []
        layout.tupleNodup (hdis 2).2.1 (hdis 5).2.1 hstore (hdis 6).2.1 (hdis 0).2.1 (hdis 1).2.1
        hsn hsA hsB hsS (fun i hi => ⟨(hskkeep _ (by simp [hi])).trans (hvals i hi).1, (hvals i hi).2⟩)
        (storedIndices_nil hblankS) (by simp [layout.tupleLength])
    let w := unpadValues n (digits.map vals)
    have hqtuple : storedIndices q tuple ((occurrences w).map Fin.val) := by
      rw [unpadValues_occurrences]
      simpa using hqt
    have hqbank (bank : List (Fin k)) (hbank : List.Disjoint tuple bank)
        (hmem : ∀ j ∈ bank, j ∈ digits ++ left ++ right) (is : List ℕ)
        (hbankrep : storedIndices r bank is) : storedIndices q bank is := by
      refine ⟨hbankrep.1, ?_⟩
      exact (map_stack_eq_of_eqOn (fun j hj =>
        let he := houtside (hmem j hj)
        (hqk j (fun ht => List.disjoint_left.mp hbank ht hj) (he 0) (he 1) (he 5)).trans
          (hskkeep j (hmem j hj)))).trans hbankrep.2
    have hctl' : Function.Injective (coefficientControls ctl) :=
      layout.ctlInj.comp (fun a b h => Fin.ext (congrArg (Fin.val : Fin 7 → ℕ) h))
    have hqS : q.stack (ctl 2) = [] :=
      (hqk _ (hdis 2).2.1 (hneq (by decide)) (hneq (by decide)) (hneq (by decide))).trans hsS
    obtain ⟨a', c, hc, hct, haA, haB, hah, hao, hak⟩ :=
      compareAndEmit_executes x (coefficientControls ctl) hctl' tuple left right q w u v
        layout.leftLength layout.rightLength hqtuple
        (hqbank left layout.tupleLeft (fun j hj => by simp [hj]) _ hleft)
        (hqbank right layout.tupleRight (fun j hj => by simp [hj]) _ hright)
        (fun j => ⟨(hdis _).2.1, (hdis _).2.2.1, (hdis _).2.2.2⟩)
        (matchCandidates_inj ctl layout.ctlInj 3 (by decide) (by decide) (by decide) tuple left
          layout.tupleLeft (fun j => ⟨(hdis j).2.1, (hdis j).2.2.1⟩))
        (matchCandidates_inj ctl layout.ctlInj 4 (by decide) (by decide) (by decide) tuple right
          layout.tupleRight (fun j => ⟨(hdis j).2.1, (hdis j).2.2.2⟩))
        hqA hqB hqS
    have hlength : ∀ j ∈ tuple, (a'.stack j).length ≤ n + 1 := by
      intro j hj
      rw [hak j (show j ≠ ctl 0 from fun h => (hdis 0).2.1 (h ▸ hj)) (show j ≠ ctl 1 from fun h => (hdis 1).2.1 (h ▸ hj))
        (show j ≠ ctl 3 from fun h => (hdis 3).2.1 (h ▸ hj)) (show j ≠ ctl 4 from fun h => (hdis 4).2.1 (h ▸ hj))]
      exact (storedIndices_slot hqtuple hj n (fun i hi => by
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hi
        exact v.isLt.le)).1
    obtain ⟨z, e, he, het, hzt, hzh, hzo, hzk⟩ := clearBank_executes x tuple a' (n + 1) hlength
    refine ⟨z, _, Program.Executes.seq ha (Program.Executes.no (hsorted.mpr hp)
      (Program.Executes.seq hb (Program.Executes.seq hc he))), ?_, hzt,
      (hzk _ (hdis 0).2.1).trans haA, (hzk _ (hdis 1).2.1).trans haB,
      hzh.trans (hah.trans (hqh.trans hsh)), ?_, ?_⟩
    · unfold leafCost
      omega
    · simp [hzo, hao, hqo, hso, coefficientBits, hp, w]
    · intro j hj
      obtain ⟨hjT, hj0, hj1, hj3, hj4, hj5⟩ := hj
      exact (hzk j hjT).trans ((hak j hj0 hj1 hj3 hj4).trans
        ((hqk j hjT hj0 hj1 hj5).trans (hsk j hj0 hj1 hj5)))
  · have hf : matchFlag (ctl 5) (s.view x) = true :=
      Bool.eq_true_of_not_eq_false (fun h => hp (hsorted.mp h))
    refine ⟨s, _, Program.Executes.seq ha (Program.Executes.yes hf (idle_executes x s)),
      ?_, ?_, hsA, hsB, hsh, by simpa [coefficientBits, hp] using hso, ?_⟩
    · unfold leafCost
      omega
    · intro j hj
      exact (hsk j (show j ≠ ctl 0 from fun h => (hdis 0).2.1 (h ▸ hj)) (show j ≠ ctl 1 from fun h => (hdis 1).2.1 (h ▸ hj))
        (fun h => (hdis 5).2.1 (h ▸ hj))).trans (htuple j hj)
    · intro j hj
      exact hsk _ hj.2.1 hj.2.2.1 hj.2.2.2.2.2

end CoefficientLeaf


section Array

open DenseEmitArray (Clean Layout EmitterContract)
open Polynomial
open private putStack putStack_same putStack_other from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_06_ValidateInput

variable {K : ℕ}

/-- Count the admissible exponent tuples, write the list header, and then write
the coefficients in traversal order. The unary tally is discarded after the header. -/
def emitArray (ctl : Fin 7 → Fin K) (bound tally : Fin K)
    (levels : List (Fin K × Fin K)) (tuple left right : List (Fin K)) : Program K :=
  .seq (tallyTuples bound (ctl 2) (ctl 0) (ctl 1) (ctl 5) tally levels)
    (.seq (emitCount tally (ctl 0) (ctl 2))
      (.seq (clearStack tally)
        (visitTuples bound (ctl 2) (emitLeaf ctl (levels.map Prod.snd) tuple left right) levels)))

private theorem digitSlots_sublist (levels : List (Fin K × Fin K)) :
    List.Sublist (levels.map Prod.snd) (loopSlots levels) := by
  induction levels with
  | nil => exact .slnil
  | cons p ps ih => exact (ih.cons_cons p.2).cons p.1

private noncomputable def matchingsPolynomial (candidates : List (List (Fin K × Fin K))) :
    Polynomial ℕ :=
  1 + (candidates.map fun pairs => C pairs.length * (12 * (X + 1) + 7) + 2).sum

private theorem matchingsPolynomial_eval (n : ℕ) (candidates : List (List (Fin K × Fin K))) :
    (matchingsPolynomial candidates).eval n = matchingsCost (n + 1) candidates := by
  have h : ((candidates.map fun pairs =>
      C pairs.length * (12 * (X + 1) + 7) + 2 : List (Polynomial ℕ)).sum).eval n =
      (candidates.map fun pairs => pairs.length * (12 * (n + 1) + 7) + 2).sum := by
    induction candidates with
    | nil => simp
    | cons pairs rest ih =>
      simp only [List.map_cons, List.sum_cons, eval_add, ih, eval_mul, eval_C,
        eval_ofNat, eval_X, eval_one]
  simp only [matchingsPolynomial, matchingsCost, eval_add, eval_one, h, Nat.add_comm 1]

private noncomputable def leafPolynomial (digits tuple left right : List (Fin K)) : Polynomial ℕ :=
  C (orderChecks digits).length * (12 * X + 7) +
    C digits.length * (16 * X + C tuple.length + 12) +
    matchingsPolynomial (matchCandidates tuple left) +
    matchingsPolynomial (matchCandidates tuple right) +
    C tuple.length * (2 * (X + 1) + 1) + 14

private theorem leafPolynomial_eval (digits tuple left right : List (Fin K)) (n : ℕ) :
    (leafPolynomial digits tuple left right).eval n = leafCost digits tuple left right n := by
  simp [leafPolynomial, leafCost, matchingsPolynomial_eval]

private abbrev controls (ctl : Fin 7 → Fin K) (bound tally : Fin K) :=
  bound :: tally :: (List.finRange 7).map ctl

private abbrev dataSlots (levels : List (Fin K × Fin K)) (tuple left right : List (Fin K)) :=
  loopSlots levels ++ (tuple ++ (left ++ right))

private theorem layout_parts {ctl : Fin 7 → Fin K} {bound tally levels tuple left right}
    (layout : Layout ctl bound tally levels tuple left right) :
    (controls ctl bound tally).Nodup ∧ (dataSlots levels tuple left right).Nodup ∧
      (controls ctl bound tally).Disjoint (dataSlots levels tuple left right) := by
  have hn : (controls ctl bound tally ++ dataSlots levels tuple left right).Nodup := by
    simpa only [controls, dataSlots, List.cons_append, List.append_assoc] using layout.disjointSlots
  obtain ⟨hc, hd, hcd⟩ := List.nodup_append.mp hn
  exact ⟨hc, hd, fun a ha hb => hcd a ha a hb rfl⟩

private theorem controls_injective {ctl : Fin 7 → Fin K} {bound tally}
    (h : (controls ctl bound tally).Nodup) : Function.Injective ctl := by
  have hn := (List.nodup_cons.mp (List.nodup_cons.mp h).2).2
  intro i j hij
  exact (List.nodup_map_iff_inj_on (List.nodup_finRange 7)).mp hn
    i (List.mem_finRange _) j (List.mem_finRange _) hij

private theorem mem_controls (ctl : Fin 7 → Fin K) (bound tally : Fin K) (i : Fin 7) :
    ctl i ∈ controls ctl bound tally := by simp [controls]

private theorem controls_bound_ne {ctl : Fin 7 → Fin K} {bound tally}
    (h : (controls ctl bound tally).Nodup) (i : Fin 7) : bound ≠ ctl i :=
  fun e => (List.nodup_cons.mp h).1 (by simp [e])

private theorem controls_tally_ne {ctl : Fin 7 → Fin K} {bound tally}
    (h : (controls ctl bound tally).Nodup) (i : Fin 7) : tally ≠ ctl i :=
  fun e => (List.nodup_cons.mp (List.nodup_cons.mp h).2).1 (by simp [e])

private theorem array_loop_layout {ctl : Fin 7 → Fin K} {bound tally levels tuple left right}
    (layout : Layout ctl bound tally levels tuple left right) :
    (bound :: ctl 2 :: loopSlots levels).Nodup := by
  obtain ⟨hc, hd, hcd⟩ := layout_parts layout
  have hd' := (List.nodup_append.mp hd).1
  have keep a (ha : a ∈ controls ctl bound tally) : a ∉ loopSlots levels :=
    fun hj => List.disjoint_left.mp hcd ha (List.mem_append_left _ hj)
  exact List.nodup_cons.mpr ⟨by
    simpa only [List.mem_cons, not_or] using
      And.intro (controls_bound_ne hc 2) (keep bound (by simp [controls])),
    List.nodup_cons.mpr ⟨keep (ctl 2) (mem_controls ctl bound tally 2), hd'⟩⟩

private theorem array_leaf_layout {ctl : Fin 7 → Fin K} {bound tally levels tuple left right}
    (layout : Layout ctl bound tally levels tuple left right) :
    LeafLayout ctl (levels.map Prod.snd) tuple left right := by
  obtain ⟨hc, hd, hcd⟩ := layout_parts layout
  obtain ⟨hloop, hrest, hlooprest⟩ := List.nodup_append.mp hd
  obtain ⟨htuple, _, htupleData⟩ := List.nodup_append.mp hrest
  refine ⟨controls_injective hc, (digitSlots_sublist levels).nodup hloop, htuple, ?_, ?_, ?_, ?_,
    by simpa using layout.tupleWidth, layout.tupleWidth.trans layout.leftWidth.symm,
    layout.tupleWidth.trans layout.rightWidth.symm⟩
  · intro i hi
    apply List.disjoint_left.mp hcd (mem_controls ctl bound tally i)
    simp only [List.mem_append] at hi ⊢
    rcases hi with ((h | h) | h) | h
    · exact Or.inl ((digitSlots_sublist levels).subset h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · intro a ha hb
    exact hlooprest a ((digitSlots_sublist levels).subset ha) a (List.mem_append_left _ hb) rfl
  · intro a ha hb
    exact htupleData a ha a (List.mem_append_left _ hb) rfl
  · intro a ha hb
    exact htupleData a ha a (List.mem_append_right _ hb) rfl

private theorem array_data_ne {ctl : Fin 7 → Fin K} {bound tally levels tuple left right}
    (layout : Layout ctl bound tally levels tuple left right)
    {j a : Fin K} (hj : j ∈ dataSlots levels tuple left right)
    (ha : a ∈ controls ctl bound tally) : j ≠ a :=
  fun e => List.disjoint_left.mp (layout_parts layout).2.2 ha (e ▸ hj)

private theorem tallyArray_executes {ctl : Fin 7 → Fin K} {bound tally levels tuple left right}
    (layout : Layout ctl bound tally levels tuple left right) (x : Bits) (r : Registers K)
    (n : ℕ) (hb : r.stack bound = List.replicate (n + 1) true)
    (clean : Clean ctl tally levels tuple r) :
    ∃ s t, (tallyTuples bound (ctl 2) (ctl 0) (ctl 1) (ctl 5) tally levels).Executes x r s t ∧
      t ≤ tupleCost (n + 1) ((orderChecks (levels.map Prod.snd)).length * (12 * n + 7) + 3)
        levels.length ∧ s.stack tally = List.replicate (denseWords n levels.length).length true ∧
      s.head = r.head ∧ s.reversed = r.reversed ∧
      ∀ j, j ≠ tally → j ≠ ctl 5 → s.stack j = r.stack j := by
  have hc := (layout_parts layout).1
  have hi := controls_injective hc
  have hne {i j : Fin 7} (h : i ≠ j) : ctl i ≠ ctl j := hi.ne h
  have hbt : bound ≠ tally := fun e => (List.nodup_cons.mp hc).1 (by simp [e])
  have hloop {j} (hj : j ∈ loopSlots levels) (i : Fin 7) : j ≠ ctl i :=
    array_data_ne layout (List.mem_append_left _ hj) (mem_controls ctl bound tally i)
  have hchecks : ∀ p ∈ orderChecks (levels.map Prod.snd),
      Function.Injective (compareSlots (ctl 0) (ctl 1) (ctl 2) (ctl 5) p) := by
    intro p hp
    have h := orderChecks_mem hp
    exact compareSlots_inj ctl hi 5 (by decide) (by decide) (by decide) p
      (orderChecks_ne (array_leaf_layout layout).digitsNodup hp)
      (fun i _ => hloop ((digitSlots_sublist levels).subset h.1) i)
      (fun i _ => hloop ((digitSlots_sublist levels).subset h.2) i)
  obtain ⟨s, t, hs, ht, hsT, hsa, hsb, hhead, hout, hkeep⟩ :=
    tallyTuples_executes x bound (ctl 2) (ctl 0) (ctl 1) (ctl 5) tally levels n 0 r
      (array_loop_layout layout) (hne (by decide)) (hne (by decide))
      (controls_tally_ne hc 0) (controls_tally_ne hc 1) (controls_tally_ne hc 5)
      (hne (by decide)) (hne (by decide)) (hne (by decide)) (controls_tally_ne hc 2).symm
      (controls_bound_ne hc 0) (controls_bound_ne hc 1) (controls_bound_ne hc 5) hbt
      (fun j hj => ⟨hloop hj 0, hloop hj 1, hloop hj 5,
        array_data_ne layout (List.mem_append_left _ hj) (by simp [controls])⟩)
      hchecks clean.1 clean.2.1 clean.2.2.1 (by simpa using clean.2.2.2.1) hb clean.2.2.2.2.1
  refine ⟨s, t, hs, ht, by simpa using hsT, hhead, hout, ?_⟩
  intro j hjt hjf
  by_cases ha : j = ctl 0
  · simpa only [ha, clean.1] using hsa
  by_cases hb' : j = ctl 1
  · simpa only [hb', clean.2.1] using hsb
  exact hkeep j ha hb' hjf hjt

private theorem emitArrayBody_executes {ctl : Fin 7 → Fin K} {bound tally levels tuple left right}
    (layout : Layout ctl bound tally levels tuple left right) (x : Bits) (r : Registers K)
    {n : ℕ} (u v : WordData n) (hb : r.stack bound = List.replicate (n + 1) true)
    (harity : r.stack (ctl 6) = List.replicate n true)
    (clean : Clean ctl tally levels tuple r)
    (hleft : storedIndices r left ((occurrences u).map Fin.val))
    (hright : storedIndices r right ((occurrences v).map Fin.val)) :
    let digits := levels.map Prod.snd
    ∃ z t, (visitTuples bound (ctl 2) (emitLeaf ctl digits tuple left right) levels).Executes
      x r z t ∧ t ≤ tupleCost (n + 1) (leafCost digits tuple left right n) levels.length ∧
      z.head = r.head ∧
      z.reversed = ((denseDifference levels.length u v).flatMap encodeRat).reverse ++ r.reversed ∧
      ∀ j, j ≠ ctl 3 → j ≠ ctl 4 → j ≠ ctl 5 → z.stack j = r.stack j := by
  dsimp only
  let digits := levels.map Prod.snd
  let frame := leafFrame ctl tuple
  let invariantSlot (j : Fin K) : Prop :=
    j ∉ loopSlots levels ∧ j ≠ ctl 3 ∧ j ≠ ctl 4 ∧ j ≠ ctl 5
  let P (out : Bits) (s : Registers K) : Prop :=
    s.head = r.head ∧ s.reversed = out ∧
      ∀ j, invariantSlot j → s.stack j = r.stack j
  have hc := (layout_parts layout).1
  have hne {i j : Fin 7} (h : i ≠ j) : ctl i ≠ ctl j := (controls_injective hc).ne h
  have hloop := (List.nodup_append.mp (layout_parts layout).2.1).2.2
  have hpCtl (i : Fin 7) (h3 : i ≠ 3) (h4 : i ≠ 4) (h5 : i ≠ 5) :
      invariantSlot (ctl i) :=
    ⟨fun h => array_data_ne layout (List.mem_append_left _ h) (mem_controls ctl bound tally i) rfl,
      hne h3, hne h4, hne h5⟩
  have hpBank {j} (hj : j ∈ tuple ++ (left ++ right)) : invariantSlot j :=
    ⟨fun h => hloop j h j hj rfl,
      fun e => array_data_ne layout (List.mem_append_right _ hj) (mem_controls ctl bound tally 3) e,
      fun e => array_data_ne layout (List.mem_append_right _ hj) (mem_controls ctl bound tally 4) e,
      fun e => array_data_ne layout (List.mem_append_right _ hj) (mem_controls ctl bound tally 5) e⟩
  have hbFrame : frame bound := ⟨fun ht => array_data_ne layout
      (by simp [dataSlots, ht]) (by simp [controls]) (show bound = bound from rfl),
    controls_bound_ne hc 0, controls_bound_ne hc 1, controls_bound_ne hc 3,
    controls_bound_ne hc 4, controls_bound_ne hc 5⟩
  have hsFrame : frame (ctl 2) := ⟨fun ht => array_data_ne layout
      (by simp [dataSlots, ht]) (mem_controls ctl bound tally 2) rfl,
    hne (by decide), hne (by decide), hne (by decide), hne (by decide), hne (by decide)⟩
  have hlFrame (j) (hj : j ∈ loopSlots levels) : frame j := by
    have h (i : Fin 7) := array_data_ne layout (List.mem_append_left _ hj)
      (mem_controls ctl bound tally i)
    exact ⟨fun ht => hloop j hj j (List.mem_append_left _ ht) rfl, h 0, h 1, h 3, h 4, h 5⟩
  have stable : ∀ j ∈ loopSlots levels, ∀ out s bs, P out (putStack s j bs) ↔ P out s := by
    intro j hj out s bs
    have eq (a) (ha : invariantSlot a) : (putStack s j bs).stack a = s.stack a :=
      putStack_other _ _ _ _ (fun e => ha.1 (e ▸ hj))
    change (_ ∧ _ ∧ ∀ a, invariantSlot a → (putStack s j bs).stack a = r.stack a) ↔ P out s
    constructor <;> rintro ⟨hh, ho, hk⟩
    · exact ⟨hh, ho, fun a ha => (eq a ha).symm.trans (hk a ha)⟩
    · exact ⟨hh, ho, fun a ha => (eq a ha).trans (hk a ha)⟩
  have runLeaf : ∀ is out s, (∀ i ∈ is, i < n + 1) → digitsReady s levels is → P out s →
      ∃ z t, (emitLeaf ctl digits tuple left right).Executes x s z t ∧
        t ≤ leafCost digits tuple left right n ∧ P ((coefficientBits u v is).reverse ++ out) z ∧
        ∀ j, frame j → z.stack j = s.stack j := by
    intro is out s hlim hd hp
    let vals (j : Fin K) := (s.stack j).length
    have hv : digits.map vals = is := by
      simpa only [digits, List.map_map, Function.comp_def] using digitsReady_map_length s levels is hd
    have hvals (j) (hj : j ∈ digits) : s.stack j = List.replicate (vals j) true ∧ vals j ≤ n :=
      ⟨digitsReady_repr s levels is hd j hj,
        Nat.le_of_lt_succ (hlim _ (hv ▸ List.mem_map_of_mem hj))⟩
    have hbank (bank : List (Fin K)) (hmem : ∀ j ∈ bank, j ∈ tuple ++ (left ++ right))
        (is' : List ℕ) (hst : storedIndices r bank is') : storedIndices s bank is' :=
      ⟨hst.1, (map_stack_eq_of_eqOn (fun j hj => hp.2.2 j (hpBank (hmem j hj)))).trans hst.2⟩
    have htuple (j) (hj : j ∈ tuple) : s.stack j = [] :=
      (hp.2.2 j (hpBank (List.mem_append_left _ hj))).trans (clean.2.2.2.2.2 j hj)
    have h0 := (hp.2.2 _ (hpCtl 0 (by decide) (by decide) (by decide))).trans clean.1
    have h1 := (hp.2.2 _ (hpCtl 1 (by decide) (by decide) (by decide))).trans clean.2.1
    have h2 := (hp.2.2 _ (hpCtl 2 (by decide) (by decide) (by decide))).trans clean.2.2.1
    have h6 := (hp.2.2 _ (hpCtl 6 (by decide) (by decide) (by decide))).trans harity
    obtain ⟨z, t, he, ht, hzt, hz0, hz1, hzh, hzo, hzk⟩ :=
      emitLeaf_executes x ctl digits tuple left right (array_leaf_layout layout) s u v vals
        hvals htuple (hbank left (fun j hj => by simp [hj]) _ hleft)
        (hbank right (fun j hj => by simp [hj]) _ hright) h0 h1 h2 h6
    refine ⟨z, t, he, ht, ⟨hzh.trans hp.1, ?_, ?_⟩, hzk⟩
    · rw [hzo, hv, hp.2.1]
    · intro j hj
      by_cases hjt : j ∈ tuple
      · exact (hzt j hjt).trans (clean.2.2.2.2.2 j hjt).symm
      by_cases hj0 : j = ctl 0
      · exact hj0.symm ▸ hz0.trans clean.1.symm
      by_cases hj1 : j = ctl 1
      · exact hj1.symm ▸ hz1.trans clean.2.1.symm
      exact (hzk j ⟨hjt, hj0, hj1, hj.2⟩).trans (hp.2.2 j hj)
  obtain ⟨z, t, he, ht, hp, hf⟩ := visitTuples_executes x bound (ctl 2) _ levels
    (array_loop_layout layout) frame hbFrame hsFrame hlFrame (n + 1)
    (leafCost digits tuple left right n) (fun is out => (coefficientBits u v is).reverse ++ out)
    P stable runLeaf r.reversed r ⟨rfl, rfl, fun _ _ => rfl⟩ hb clean.2.2.1 clean.2.2.2.2.1
  rw [foldTuples_coefficients] at hp
  exact ⟨z, t, he, ht, hp.1, hp.2.1, fun j h3 h4 h5 => by
    by_cases hj : j ∈ loopSlots levels
    · exact hf j (hlFrame j hj)
    · exact hp.2.2 j ⟨hj, h3, h4, h5⟩⟩


theorem emitArray_executes {ctl : Fin 7 → Fin K} {bound tally levels tuple left right}
    (layout : Layout ctl bound tally levels tuple left right) :
    EmitterContract ctl bound tally levels tuple left right
      (emitArray ctl bound tally levels tuple left right) := by
  let digits := levels.map Prod.snd
  let width := levels.length
  let countCost : Polynomial ℕ := C (orderChecks digits).length * (12 * X + 7) + 3
  let bodyCost := leafPolynomial digits tuple left right
  refine ⟨tupleCostPoly (X + 1) countCost width + (18 * (X + 1) ^ width + 5) +
    tupleCostPoly (X + 1) bodyCost width, ?_⟩
  intro x r n u v harity hb clean hleft hright
  have hc := (layout_parts layout).1
  have hne {i j : Fin 7} (h : i ≠ j) : ctl i ≠ ctl j := (controls_injective hc).ne h
  let count := (denseWords n width).length
  obtain ⟨s, a, ha, hat, hst, hsh, hso, hsk⟩ := tallyArray_executes layout x r n hb clean
  obtain ⟨b, hbt, he⟩ := emitCount_executes x tally (ctl 0) (ctl 2)
    (controls_tally_ne hc 0) (controls_tally_ne hc 2) (hne (by decide)) s count hst
    ((hsk _ (controls_tally_ne hc 0).symm (hne (by decide))).trans clean.1)
    ((hsk _ (controls_tally_ne hc 2).symm (hne (by decide))).trans clean.2.2.1)
  let header := {s with reversed := (encodeNat count).reverse ++ s.reversed}
  let ready := putStack header tally []
  have hclear := clearStack_executes x header tally
  have hclearTime : (header.stack tally).length = count := by
    change (s.stack tally).length = count
    rw [hst, List.length_replicate]
  rw [hclearTime] at hclear
  have readyKeep (j) (hj : j ≠ ctl 5) : ready.stack j = r.stack j := by
    by_cases h : j = tally
    · subst j
      exact (putStack_same _ _ _).trans clean.2.2.2.1.symm
    · exact (putStack_other _ _ _ _ h).trans (hsk j h hj)
  have readyClean : Clean ctl tally levels tuple ready := by
    refine ⟨(readyKeep _ (hne (by decide))).trans clean.1,
      (readyKeep _ (hne (by decide))).trans clean.2.1,
      (readyKeep _ (hne (by decide))).trans clean.2.2.1, putStack_same _ _ _, ?_, ?_⟩
    · intro j hj
      exact (readyKeep j (array_data_ne layout (List.mem_append_left _ hj)
        (mem_controls ctl bound tally 5))).trans (clean.2.2.2.2.1 j hj)
    · intro j hj
      exact (readyKeep j (array_data_ne layout (by simp [dataSlots, hj])
        (mem_controls ctl bound tally 5))).trans (clean.2.2.2.2.2 j hj)
  have readyBank (bank : List (Fin K)) (hbank : ∀ j ∈ bank, j ∈ left ++ right)
      (is : List ℕ) (h : storedIndices r bank is) : storedIndices ready bank is :=
    ⟨h.1, (map_stack_eq_of_eqOn (fun j hj => readyKeep j (array_data_ne layout
      (List.mem_append_right _ (List.mem_append_right _ (hbank j hj)))
        (mem_controls ctl bound tally 5)))).trans h.2⟩
  obtain ⟨z, c, hz, hct, hzh, hzo, hzk⟩ := emitArrayBody_executes layout x ready u v
    ((readyKeep _ (controls_bound_ne hc 5)).trans hb)
    ((readyKeep _ (hne (by decide))).trans harity) readyClean
    (readyBank left (fun j hj => List.mem_append_left _ hj) _ hleft)
    (readyBank right (fun j hj => List.mem_append_right _ hj) _ hright)
  have keep (j) (h3 : j ≠ ctl 3) (h4 : j ≠ ctl 4) (h5 : j ≠ ctl 5) :
      z.stack j = r.stack j := (hzk j h3 h4 h5).trans (readyKeep j h5)
  have keepData (j) (hj : j ∈ dataSlots levels tuple left right) : z.stack j = r.stack j :=
    keep j (array_data_ne layout hj (mem_controls ctl bound tally 3))
      (array_data_ne layout hj (mem_controls ctl bound tally 4))
      (array_data_ne layout hj (mem_controls ctl bound tally 5))
  have readyHead : ready.head = r.head := hsh
  have readyOut : ready.reversed = (encodeNat count).reverse ++ r.reversed :=
    congrArg ((encodeNat count).reverse ++ ·) hso
  refine ⟨z, _, Program.Executes.seq ha (Program.Executes.seq he
    (Program.Executes.seq hclear hz)), ?_, hzh.trans readyHead, ?_, ?_, ?_, keep⟩
  · have hcount : count ≤ (n + 1) ^ width := denseWords_length_le n width
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat, tupleCostPoly_eval,
      countCost, eval_C, bodyCost, leafPolynomial_eval]
    change a + (b + (2 * count + 1 + c)) ≤
      tupleCost (n + 1) ((orderChecks digits).length * (12 * n + 7) + 3) width +
        (18 * (n + 1) ^ width + 5) + tupleCost (n + 1) (leafCost digits tuple left right n) width
    change a ≤ tupleCost (n + 1) ((orderChecks digits).length * (12 * n + 7) + 3) width at hat
    change c ≤ tupleCost (n + 1) (leafCost digits tuple left right n) width at hct
    omega
  · rw [hzo, readyOut, ← List.append_assoc, ← List.reverse_append, encodeList]
    simp only [← denseDifference_eq, denseDifference, List.length_map, count, width]
  · exact ⟨(keep _ (hne (by decide)) (hne (by decide)) (hne (by decide))).trans clean.1,
      (keep _ (hne (by decide)) (hne (by decide)) (hne (by decide))).trans clean.2.1,
      (keep _ (hne (by decide)) (hne (by decide)) (hne (by decide))).trans clean.2.2.1,
      (keep _ (controls_tally_ne hc 3) (controls_tally_ne hc 4)
        (controls_tally_ne hc 5)).trans clean.2.2.2.1,
      fun j hj => (keepData j (List.mem_append_left _ hj)).trans (clean.2.2.2.2.1 j hj),
      fun j hj => (keepData j (by simp [dataSlots, hj])).trans (clean.2.2.2.2.2 j hj)⟩
  · intro j hj
    exact keepData j (List.mem_append_right _ (List.mem_append_right _ hj))

theorem array_emitter_exists : DenseEmitArray.EmitterExists := by
  intro K ctl bound tally levels tuple left right layout
  exact ⟨emitArray ctl bound tally levels tuple left right, emitArray_executes layout⟩

theorem clear_bank_exists : DenseEmitArray.ClearBankExists := by
  intro K bank
  exact ⟨clearBank bank, fun x r L hlen => clearBank_executes x bank r L hlen⟩

end Array

end JointGeometry.ReplacementReduction.DensePrinting
