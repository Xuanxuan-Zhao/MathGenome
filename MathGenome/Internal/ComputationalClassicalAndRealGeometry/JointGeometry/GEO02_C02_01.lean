import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C02_01
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C02_01_Dickson
import Mathlib.Data.Fin.Rev

/-! Admissible monomial orders and effective comparison in GEO02-C02-01. -/

namespace JointGeometry.MonomialOrders

open Specs.MonomialOrders
open scoped MonomialOrder

universe u

private theorem firstComparison_eq {o : Ordering} (ho : o ≠ .eq) :
    ∀ {n} (cmp : Fin n → Ordering),
      firstComparison n cmp = o ↔ ∃ i, (∀ j < i, cmp j = .eq) ∧ cmp i = o := by
  have then_eq (x y : Ordering) :
      x.then y = o ↔ x = o ∨ x = .eq ∧ y = o := by
    cases o with
    | lt => exact Ordering.then_eq_lt
    | eq => exact (ho rfl).elim
    | gt => exact Ordering.then_eq_gt
  intro n
  induction n with
  | zero => intro cmp; simp [firstComparison, Ne.symm ho]
  | succ n ih =>
    intro cmp
    rw [firstComparison, then_eq, ih]
    constructor
    · rintro (h | ⟨hzero, i, hprev, hi⟩)
      · exact ⟨0, by simp, h⟩
      · refine ⟨i.succ, ?_, hi⟩
        intro j hj
        refine Fin.cases ?_ (fun l hl => hprev l (Fin.succ_lt_succ_iff.mp hl)) j hj
        exact fun _ => hzero
    · rintro ⟨i, hprev, hi⟩
      refine Fin.cases (fun _ hi => Or.inl hi) (fun l hprev hi => Or.inr ?_) i hprev hi
      exact ⟨hprev 0 (Fin.pos_iff_ne_zero.mpr (Fin.succ_ne_zero _)), l,
        fun j hj => hprev j.succ (Fin.succ_lt_succ_iff.mpr hj), hi⟩

private theorem compare_correct {α : Type*} [LinearOrder α] {a b : α} {o : Ordering}
    (hlt : o = .lt ↔ a < b) (hgt : o = .gt ↔ b < a) :
    o = compare a b := by
  rcases lt_trichotomy a b with h | rfl | h
  · rw [hlt.mpr h, compare_lt_iff_lt.mpr h]
  · have hl : o ≠ .lt := fun h => (lt_irrefl a) (hlt.mp h)
    have hg : o ≠ .gt := fun h => (lt_irrefl a) (hgt.mp h)
    cases o <;> simp_all
  · rw [hgt.mpr h, compare_gt_iff_gt.mpr h]

private theorem lexCompare_lt {n : ℕ} {a b : Exponent n} :
    lexCompare a b = .lt ↔ lexLess a b := by
  simp only [lexCompare, firstComparison_eq (by decide : Ordering.lt ≠ .eq),
    compare_eq_iff_eq, compare_lt_iff_lt, lexLess]

private theorem lexCompare_gt {n : ℕ} {a b : Exponent n} :
    lexCompare a b = .gt ↔ lexLess b a := by
  simp only [lexCompare, firstComparison_eq (by decide : Ordering.gt ≠ .eq),
    compare_eq_iff_eq, compare_gt_iff_gt, lexLess]
  exact exists_congr fun _ => and_congr (forall_congr' fun _ => imp_congr_right fun _ => eq_comm) Iff.rfl

theorem lex_lt_iff {n : ℕ} {a b : Exponent n} :
    a ≺[MonomialOrder.lex] b ↔ lexLess a b := Iff.rfl

theorem gradedLex_lt_iff {n : ℕ} {a b : Exponent n} :
    a ≺[MonomialOrder.degLex] b ↔
      a.degree < b.degree ∨ a.degree = b.degree ∧ lexLess a b := by
  rw [MonomialOrder.degLex_lt_iff, Finsupp.DegLex.lt_iff]
  rfl

theorem lexOrder : Specs.MonomialOrders.lexOrder := by
  intro n a b
  exact ⟨lex_lt_iff, compare_correct (lexCompare_lt.trans lex_lt_iff.symm)
    (lexCompare_gt.trans lex_lt_iff.symm)⟩

theorem gradedLexOrder : Specs.MonomialOrders.gradedLexOrder := by
  intro n a b
  refine ⟨gradedLex_lt_iff, compare_correct ?_ ?_⟩
  · simp only [gradedLexCompare, Ordering.then_eq_lt, compare_lt_iff_lt, compare_eq_iff_eq,
      lexCompare_lt, gradedLex_lt_iff]
  · simp only [gradedLexCompare, Ordering.then_eq_gt, compare_gt_iff_gt, compare_eq_iff_eq,
      lexCompare_gt, gradedLex_lt_iff]
    rw [eq_comm (a := a.degree) (b := b.degree)]

/-- A linear order on finite exponent vectors that extends the coordinatewise
order and respects translation is well-founded by Dickson's lemma. -/
private noncomputable def ofKey {n : ℕ} {α : Type*} [LinearOrder α]
    (key : Exponent n → α) (hinj : Function.Injective key)
    (hmono : Monotone key)
    (hadd : ∀ a b c, key a < key b → key (a + c) < key (b + c)) :
    MonomialOrder.{0, 0} (Fin n) := by
  let coordinatewiseAdd := (inferInstance : AddCommMonoid (Exponent n))
  let synOrder := LinearOrder.lift' key hinj
  have hle : ∀ a b : Exponent n, a ≤ b → key a ≤ key b := hmono
  exact
    { syn := Exponent n
      addCommMonoidSyn := coordinatewiseAdd
      linearOrderSyn := synOrder
      toSyn := AddEquiv.refl _
      toSyn_monotone := hle
      isOrderedAddMonoid_syn := by
        let _ : Preorder (Exponent n) := synOrder.toPreorder
        refine { add_le_add_left := ?_ }
        intro a b h c
        change key a ≤ key b at h
        change key (a + c) ≤ key (b + c)
        rcases h.lt_or_eq with h | h
        · exact (hadd a b c h).le
        · rw [hinj h]
      wellFoundedLT_syn := by
        change WellFounded (fun a b => key a < key b)
        rw [wellFounded_iff_isEmpty_descending_chain]
        refine ⟨fun ⟨a, h⟩ => ?_⟩
        have hanti : StrictAnti (key ∘ a) := strictAnti_nat_of_succ_lt h
        obtain ⟨i, j, hij, hle'⟩ := wellQuasiOrdered_le a
        exact (hanti hij).not_ge (hle _ _ hle') }

private def gradedReverseLexKey {n : ℕ} (a : Exponent n) :
    Lex (ℕ × Colex (Fin n → ℕᵒᵈ)) :=
  toLex (a.degree, toColex fun i => OrderDual.toDual (a i))

private theorem gradedReverseLexKey_injective (n : ℕ) :
    Function.Injective (@gradedReverseLexKey n) := by
  intro a b h
  exact Finsupp.ext fun i => congrFun (congrArg (fun x => ofColex (ofLex x).2) h) i

private theorem gradedReverseLexKey_lt {n : ℕ} {a b : Exponent n} :
    gradedReverseLexKey a < gradedReverseLexKey b ↔ gradedReverseLexLess a b := by
  rw [gradedReverseLexKey, gradedReverseLexKey, Prod.Lex.toLex_lt_toLex]
  rfl

/-- Graded reverse lexicographic order on the indexed variables. -/
noncomputable def gradedReverseLex (n : ℕ) : MonomialOrder.{0, 0} (Fin n) :=
  ofKey gradedReverseLexKey (gradedReverseLexKey_injective n)
    (fun a b hab => by
      rcases eq_or_ne a b with rfl | hne
      · exact le_rfl
      · have hd : a.degree < b.degree := by
          have hsub : b - a ≠ 0 := by
            intro hz
            exact hne (by simpa [hz] using (add_tsub_cancel_of_le hab : a + (b - a) = b))
          rw [← add_tsub_cancel_of_le hab, map_add]
          exact Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero fun h =>
            hsub ((Finsupp.degree_eq_zero_iff _).mp h))
        exact (gradedReverseLexKey_lt.mpr (Or.inl hd)).le)
    (fun a b c h => by
      apply gradedReverseLexKey_lt.mpr
      rcases gradedReverseLexKey_lt.mp h with h | ⟨h, i, hprev, hi⟩
      · exact Or.inl (by simpa only [map_add, add_lt_add_iff_right] using h)
      · refine Or.inr ⟨by simpa only [map_add, add_left_inj] using h, i, ?_, ?_⟩
        · intro j hj
          simp only [Finsupp.add_apply, add_left_inj]
          exact hprev j hj
        · simpa only [Finsupp.add_apply, add_lt_add_iff_right] using hi)

theorem gradedReverseLex_lt_iff {n : ℕ} {a b : Exponent n} :
    a ≺[gradedReverseLex n] b ↔ gradedReverseLexLess a b :=
  gradedReverseLexKey_lt

private theorem reverseComparison_iff {n : ℕ} (cmp : Fin n → Ordering)
    {o : Ordering} (ho : o ≠ .eq) :
    firstComparison n (fun i => cmp i.rev) = o ↔
      ∃ i, (∀ j > i, cmp j = .eq) ∧ cmp i = o := by
  rw [firstComparison_eq ho]
  constructor
  · rintro ⟨i, hprev, hi⟩
    exact ⟨i.rev, fun j hj => by simpa using hprev j.rev (by simpa using (Fin.rev_lt_rev.mpr hj)), hi⟩
  · rintro ⟨i, hprev, hi⟩
    refine ⟨i.rev, fun j hj => hprev j.rev ?_, by simpa using hi⟩
    simpa using (Fin.rev_lt_rev.mpr hj)

theorem gradedReverseLex_compare {n : ℕ} (a b : Exponent n) :
    gradedReverseLexCompare a b = compare ((gradedReverseLex n).toSyn a)
      ((gradedReverseLex n).toSyn b) := by
  apply compare_correct
  · rw [gradedReverseLexCompare, Ordering.then_eq_lt,
      reverseComparison_iff (fun i => compare (b i) (a i)) (by decide)]
    simp only [compare_lt_iff_lt, compare_eq_iff_eq, gradedReverseLex_lt_iff, gradedReverseLexLess]
    exact or_congr Iff.rfl (and_congr_right fun _ =>
      exists_congr fun _ => and_congr (forall_congr' fun _ => imp_congr_right fun _ => eq_comm) Iff.rfl)
  · rw [gradedReverseLexCompare, Ordering.then_eq_gt,
      reverseComparison_iff (fun i => compare (b i) (a i)) (by decide)]
    simp only [compare_gt_iff_gt, compare_eq_iff_eq, gradedReverseLex_lt_iff, gradedReverseLexLess]
    rw [eq_comm (a := a.degree) (b := b.degree)]

theorem gradedReverseLexOrder : Specs.MonomialOrders.gradedReverseLexOrder :=
  fun n => ⟨gradedReverseLex n, fun a b => ⟨gradedReverseLex_lt_iff, gradedReverseLex_compare a b⟩⟩

section Blocks

variable {n k : ℕ} {size : Fin k → ℕ} (e : BlockPartition n k size)
  (orders : ∀ i, MonomialOrder.{0, u} (Fin (size i)))

@[simp] theorem blockPart_apply (i : Fin k) (a : Exponent n) (j : Fin (size i)) :
    blockPart e i a j = a (e.symm ⟨i, j⟩) := rfl

@[simp] theorem blockPart_add (i : Fin k) (a b : Exponent n) :
    blockPart e i (a + b) = blockPart e i a + blockPart e i b := by
  ext j
  rfl

private def blockKey (a : Exponent n) : (Πₗ i : Fin k, (orders i).syn) :=
  toLex fun i => (orders i).toSyn (blockPart e i a)

private theorem blockKey_injective : Function.Injective (blockKey e orders) := by
  intro a b h
  ext j
  rcases hpos : e j with ⟨i, l⟩
  have hi := (orders i).toSyn.injective (congrFun (congrArg ofLex h) i)
  simpa [← hpos] using congrArg (fun x : Exponent (size i) => x l) hi

private theorem blockKey_lt {a b : Exponent n} :
    blockKey e orders a < blockKey e orders b ↔ blockLess e orders a b := by
  change (∃ i, (∀ j < i, (orders j).toSyn (blockPart e j a) =
    (orders j).toSyn (blockPart e j b)) ∧
      (orders i).toSyn (blockPart e i a) < (orders i).toSyn (blockPart e i b)) ↔ _
  simp only [blockLess, EmbeddingLike.apply_eq_iff_eq]

/-- The leftmost differing block decides the comparison for any finite partition
and any family of constituent monomial orders. -/
noncomputable def blockOrder : MonomialOrder.{0, 0} (Fin n) :=
  ofKey (blockKey e orders) (blockKey_injective e orders)
    (fun a b hab => Pi.toLex_monotone (fun i => (orders i).toSyn_monotone (fun j => hab _)))
    (fun a b c h => by
      apply (blockKey_lt e orders).mpr
      obtain ⟨i, hprev, hi⟩ := (blockKey_lt e orders).mp h
      refine ⟨i, fun j hj => by simp [hprev j hj], ?_⟩
      simpa only [blockPart_add, map_add, add_lt_add_iff_right] using hi)

theorem block_lt_iff {a b : Exponent n} :
    a ≺[blockOrder e orders] b ↔ blockLess e orders a b :=
  blockKey_lt e orders

theorem block_compare
    (cmp : ∀ i, Exponent (size i) → Exponent (size i) → Ordering)
    (hcmp : ∀ i x y, cmp i x y = compare ((orders i).toSyn x) ((orders i).toSyn y))
    (a b : Exponent n) :
    blockCompare e cmp a b = compare ((blockOrder e orders).toSyn a)
      ((blockOrder e orders).toSyn b) := by
  apply compare_correct
  · simp only [blockCompare, firstComparison_eq (by decide : Ordering.lt ≠ .eq), hcmp,
      compare_lt_iff_lt, compare_eq_iff_eq, EmbeddingLike.apply_eq_iff_eq, block_lt_iff, blockLess]
  · simp only [blockCompare, firstComparison_eq (by decide : Ordering.gt ≠ .eq), hcmp,
      compare_gt_iff_gt, compare_eq_iff_eq, EmbeddingLike.apply_eq_iff_eq, block_lt_iff, blockLess]
    exact exists_congr fun _ => and_congr (forall_congr' fun _ => imp_congr_right fun _ => eq_comm) Iff.rfl

end Blocks

theorem successiveBlockOrder : Specs.MonomialOrders.successiveBlockOrder.{u} :=
  fun e orders => ⟨blockOrder e orders, fun _ _ => block_lt_iff e orders, block_compare e orders⟩

theorem admissibility : Specs.MonomialOrders.admissibility.{u} := by
  intro n m
  refine ⟨fun a => by simpa only [map_zero] using m.zero_le (m.toSyn a), ?_, ?_⟩
  · intro a b c
    rw [map_add, map_add, add_lt_add_iff_right]
  · exact InvImage.wf m.toSyn wellFounded_lt

theorem dickson : Specs.MonomialOrders.dickson :=
  ⟨Dickson.finiteMinima, Dickson.existsMinimalLE⟩

theorem monomialIdeals : Specs.MonomialOrders.monomialIdeals.{u} :=
  ⟨Dickson.minimalMonomialGenerators, Dickson.noStrictMonoMonomialIdeals⟩

end JointGeometry.MonomialOrders
