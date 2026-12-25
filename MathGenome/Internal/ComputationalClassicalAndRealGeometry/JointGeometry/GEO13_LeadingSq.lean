import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Partitions
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_LeadingSq
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.List.OfFn
import Mathlib.RingTheory.MvPolynomial.Basic

namespace JointGeometry.GEO13

open scoped BigOperators
open Specs.JointGeometry.GEO13 (SqPolynomial totalSquare square squareOnProduct
  exponentLexLT differenceTail LeadingSqBlockPattern LeadingSqMonomial)

private abbrev History (n k : ℕ) := Fin k → Fin n → Bool

private def bit (b : Bool) : ℕ := if b then 1 else 0

private def height {n k : ℕ} (h : History n k) (x : Fin n) : ℕ :=
  ∑ t, bit (h t x)

private def columnCost {k : ℕ} (b : Fin k → Bool) (t : Fin k) : ℕ :=
  if b t then 2 ^ (∑ j : Fin k, if t < j then bit (b j) else 0) else 0

private def budget {n k : ℕ} (h : History n k) (t : Fin k) : ℕ :=
  ∑ x, columnCost (fun j => h j x) t

private noncomputable def powers {n : ℕ} (a : Fin n → ℕ) : SqPolynomial n :=
  ∏ x, MvPolynomial.X x ^ (2 ^ a x)

private noncomputable def exponent {n : ℕ} (a : Fin n → ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun x => 2 ^ a x)

@[simp] private theorem exponent_apply {n : ℕ} (a : Fin n → ℕ) (x : Fin n) :
    exponent a x = 2 ^ a x := rfl

private theorem powers_eq_monomial {n : ℕ} (a : Fin n → ℕ) :
    powers a = MvPolynomial.monomial (exponent a) 1 := by
  classical
  unfold powers
  simp_rw [MvPolynomial.X_pow_eq_monomial, ← MvPolynomial.monomial_sum_one]
  apply congrArg (fun d => MvPolynomial.monomial d (1 : ZMod 2))
  ext x
  simp [Finsupp.single_apply]

private theorem square_sum {n : ℕ} {α : Type*} (s : Finset α)
    (f : α → SqPolynomial n) (d : ℕ) :
    square d (∑ x ∈ s, f x) = ∑ x ∈ s, square d (f x) := by
  simp [square, map_sum, Polynomial.finsetSum_coeff]

private theorem square_zero {n : ℕ} (s : ℕ) :
    square s (0 : SqPolynomial n) = 0 := by simp [square]

private theorem totalSquare_variable_power {n : ℕ} (x : Fin n) (a : ℕ) :
    totalSquare (MvPolynomial.X x ^ (2 ^ a) : SqPolynomial n) =
      ∑ b : Bool, Polynomial.monomial (if b then 2 ^ a else 0)
        (MvPolynomial.X x ^ (2 ^ (a + bit b))) := by
  rw [map_pow]
  rw [totalSquare, MvPolynomial.eval₂Hom_X']
  rw [add_pow_char_pow (p := 2), mul_pow, ← map_pow, ← map_pow, ← pow_mul]
  simp [bit, pow_succ, mul_comm,
    ← Polynomial.C_mul_X_pow_eq_monomial, add_comm]

private theorem product_polynomial_monomials {α R : Type*} [CommSemiring R]
    (s : Finset α) (d : α → ℕ) (p : α → R) :
    (∏ x ∈ s, Polynomial.monomial (d x) (p x)) =
      Polynomial.monomial (∑ x ∈ s, d x) (∏ x ∈ s, p x) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.sum_insert hx, ih,
      Polynomial.monomial_mul_monomial]

private theorem square_powers {n : ℕ} (a : Fin n → ℕ) (s : ℕ) :
    square s (powers a) =
      ∑ b : Fin n → Bool, if (∑ x, if b x then 2 ^ a x else 0) = s
        then powers (fun x => a x + bit (b x)) else 0 := by
  classical
  unfold square powers
  rw [map_prod]
  simp_rw [totalSquare_variable_power]
  rw [Finset.prod_univ_sum]
  simp_rw [Fintype.piFinset_univ, Polynomial.finsetSum_coeff,
    product_polynomial_monomials, Polynomial.coeff_monomial]

private theorem height_cons {n k : ℕ} (b : Fin n → Bool) (h : History n k) (x : Fin n) :
    height (Fin.cons b h) x = height h x + bit (b x) := by
  simp [height, Fin.sum_univ_succ, Nat.add_comm]

private theorem budget_cons_zero {n k : ℕ} (b : Fin n → Bool) (h : History n k) :
    budget (Fin.cons b h) 0 = ∑ x, if b x then 2 ^ height h x else 0 := by
  simp [budget, columnCost, Fin.sum_univ_succ, height]

private theorem budget_cons_succ {n k : ℕ} (b : Fin n → Bool) (h : History n k) (t : Fin k) :
    budget (Fin.cons b h) t.succ = budget h t := by
  simp [budget, columnCost, Fin.sum_univ_succ]

/-- Each history contributes a monomial exactly when its degree increments
match the requested square indices. -/
private theorem doubling_expansion (n k : ℕ) (a : Fin k → ℕ) :
    (List.ofFn a).foldr square (∏ x : Fin n, MvPolynomial.X x) =
      ∑ h : History n k, if budget h = a then powers (height h) else 0 := by
  classical
  induction k with
  | zero =>
    have he : (List.ofFn a) = [] := by simp
    rw [he]
    let h : History n 0 := Fin.elim0
    have hb : budget h = a := Subsingleton.elim _ _
    rw [Fintype.sum_eq_single h]
    · simp [hb, height, powers]
    · intro h' hne
      exact (hne (Subsingleton.elim _ _)).elim
  | succ k ih =>
    rw [List.ofFn_succ, List.foldr_cons, ih, square_sum]
    let e := Fin.consEquiv (fun _ : Fin (k + 1) => Fin n → Bool)
    rw [← Fintype.sum_equiv e (g := fun h =>
      if budget h = a then powers (height h) else 0) (f := fun p =>
      if budget (Fin.cons p.1 p.2) = a then powers (height (Fin.cons p.1 p.2)) else 0)
      (fun _ => rfl), Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro h _
    have hcondition (b : Fin n → Bool) :
        budget (Fin.cons b h) = a ↔
          budget h = Fin.tail a ∧ (∑ x, if b x then 2 ^ height h x else 0) = a 0 := by
      constructor
      · intro hh
        exact ⟨funext fun t => (budget_cons_succ b h t).symm.trans (congrFun hh t.succ),
          (budget_cons_zero b h).symm.trans (congrFun hh 0)⟩
      · rintro ⟨ht, hz⟩
        funext t
        refine Fin.cases ?_ (fun j => ?_) t
        · exact (budget_cons_zero b h).trans hz
        · exact (budget_cons_succ b h j).trans (congrFun ht j)
    change square (a 0) (if budget h = Fin.tail a then powers (height h) else 0) = _
    by_cases hh : budget h = Fin.tail a
    · rw [ite_eq_left hh, square_powers]
      apply Finset.sum_congr rfl
      intro b _
      simp [hcondition, hh, funext (height_cons b h)]
    · simp [hh, hcondition, square_zero]

/-- The count of a prefix in the finite set of time indices. -/
private theorem sum_prefix (k l : ℕ) :
    (∑ j : Fin k, if j.val < l then 1 else 0) = min k l := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    split <;> omega

private theorem sum_interval {k : ℕ} (t l : Fin k) (ht : t ≤ l) :
    (∑ j : Fin k, if t < j ∧ j ≤ l then 1 else 0) = l.val - t.val := by
  have hsplit (j : Fin k) : (if j.val < l.val + 1 then 1 else 0 : ℕ) =
      (if j.val < t.val + 1 then 1 else 0) + (if t < j ∧ j ≤ l then 1 else 0) := by
    change t.val ≤ l.val at ht
    by_cases h₁ : j.val < t.val + 1 <;>
      by_cases h₂ : j.val < l.val + 1 <;>
        by_cases h₃ : t.val < j.val ∧ j.val ≤ l.val <;>
          simp only [Fin.lt_def, Fin.le_def, h₁, h₂, h₃, and_true, ite_true, ite_false] <;> omega
  have hs := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin k))) rfl (fun j _ => hsplit j)
  rw [Finset.sum_add_distrib, sum_prefix, sum_prefix,
    min_eq_right (by omega : l.val + 1 ≤ k),
    min_eq_right (by omega : t.val + 1 ≤ k)] at hs
  omega

private def costWeight (t j : ℕ) : ℕ := if t ≤ j then 2 ^ (j - t) else 0

private def indexBudget {k : ℕ} (a : Fin k → ℕ) (t : ℕ) : ℕ :=
  ∑ j : Fin k, costWeight t j.val * a j

private def tailCount {k : ℕ} (a : Fin k → ℕ) (t : Fin k) : ℕ :=
  ∑ j, if t ≤ j then a j else 0

private def canonical {k : ℕ} (a : Fin k → ℕ) (n : ℕ) : History n k :=
  fun t x => decide (x.val < tailCount a t)

private theorem cutoff_cost {k : ℕ} (t l : Fin k) :
    columnCost (fun j => decide (j ≤ l)) t = costWeight t.val l.val := by
  by_cases ht : t ≤ l
  · simp [columnCost, ht, costWeight, bit, ← ite_and, sum_interval t l ht]
  · simp [columnCost, costWeight, ht]

private theorem indexBudget_zero_above {k : ℕ} (a : Fin k → ℕ) (t : Fin k)
    (ht : ∀ j, t ≤ j → a j = 0) : indexBudget a t.val = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  by_cases h : t ≤ j
  · simp [ht j h]
  · simp [costWeight, h]

private theorem column_false_of_budget_zero {n k : ℕ} {h : History n k} {t : Fin k}
    (hz : budget h t = 0) (x : Fin n) : h t x = false := by
  have hc : columnCost (fun j => h j x) t = 0 := by
    have hs : columnCost (fun j => h j x) t ≤ budget h t :=
      Finset.single_le_sum (f := fun x => columnCost (fun j => h j x) t)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
    omega
  cases hh : h t x
  · rfl
  · simp [columnCost, hh] at hc

private def removeCount {k : ℕ} (a : Fin k → ℕ) (l : Fin k) (j : Fin k) : ℕ :=
  if j = l then a j - 1 else a j

private theorem count_decompose {k : ℕ} (a : Fin k → ℕ) (l : Fin k) (hl : 0 < a l)
    (j : Fin k) : a j = removeCount a l j + (if j = l then 1 else 0) := by
  by_cases h : j = l
  · subst j
    simp [removeCount]
    omega
  · simp [removeCount, h]

private theorem indexBudget_remove {k : ℕ} (a : Fin k → ℕ) (l : Fin k) (hl : 0 < a l)
    (t : ℕ) : indexBudget a t = indexBudget (removeCount a l) t + costWeight t l.val := by
  unfold indexBudget
  conv_lhs =>
    arg 2
    intro j
    rw [count_decompose a l hl j, Nat.mul_add]
  rw [Finset.sum_add_distrib]
  simp [mul_ite]

private theorem tailCount_remove {k : ℕ} (a : Fin k → ℕ) (l : Fin k) (hl : 0 < a l)
    (t : Fin k) : tailCount a t = tailCount (removeCount a l) t + (if t ≤ l then 1 else 0) := by
  unfold tailCount
  conv_lhs =>
    arg 2
    intro j
    rw [count_decompose a l hl j, ite_add_zero]
  rw [Finset.sum_add_distrib]
  congr 1
  calc
    (∑ j : Fin k, if t ≤ j then (if j = l then 1 else 0) else 0) =
        ∑ j : Fin k, if j = l then (if t ≤ l then 1 else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j = l <;> simp [hj]
    _ = _ := by simp

private theorem tailCount_zero_above {k : ℕ} (a : Fin k → ℕ) (l t : Fin k)
    (ha : ∀ j, l < j → a j = 0) (ht : l < t) : tailCount a t = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : t ≤ j
  · simp [hj, ha j (ht.trans_le hj)]
  · simp [hj]

private theorem canonical_first {n k : ℕ} (a : Fin k → ℕ) (l : Fin k)
    (hl : 0 < a l) (ha : ∀ j, l < j → a j = 0) (t : Fin k) :
    canonical a (n + 1) t 0 = decide (t ≤ l) := by
  by_cases ht : t ≤ l
  · have hb : a l ≤ tailCount a t := by
      simpa [ht, tailCount] using
        (Finset.single_le_sum (f := fun j : Fin k => if t ≤ j then a j else 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))
    have hp : 0 < tailCount a t := hl.trans_le hb
    simp [canonical, ht, hp]
  · simp [canonical, ht, tailCount_zero_above a l t ha (lt_of_not_ge ht)]

private theorem canonical_succ {n k : ℕ} (a : Fin k → ℕ) (l : Fin k)
    (hl : 0 < a l) (ha : ∀ j, l < j → a j = 0) (t : Fin k) (x : Fin n) :
    canonical a (n + 1) t x.succ = canonical (removeCount a l) n t x := by
  have hr := tailCount_remove a l hl t
  by_cases ht : t ≤ l
  · simp [canonical, Fin.val_succ, hr, ht]
  · have hz := tailCount_zero_above a l t ha (lt_of_not_ge ht)
    simp [ht, hz] at hr
    simp [canonical, hz, ← hr]

private theorem height_restrict {n k : ℕ} (h : History (n + 1) k) (x : Fin n) :
    height (fun t y => h t y.succ) x = height h x.succ := rfl

private theorem budget_split {n k : ℕ} (h : History (n + 1) k) (t : Fin k) :
    budget h t = columnCost (fun j => h j 0) t + budget (fun j x => h j x.succ) t := by
  simp only [budget, Fin.sum_univ_succ]

private theorem count_zero_of_sum_zero {k : ℕ} {a : Fin k → ℕ} (ha : (∑ j, a j) = 0)
    (j : Fin k) : a j = 0 := by
  have := Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  omega

private theorem canonical_of_zero {k n : ℕ} {a : Fin k → ℕ} (ha : ∀ j, a j = 0)
    (t : Fin k) (x : Fin n) : canonical a n t x = false := by
  simp [canonical, tailCount, ha]

/-- Peel off the first variable. Its maximal height forces all doublings
through the last occupied index, reducing the count at that index by one. -/
private theorem best_history {k : ℕ} (n : ℕ) (a : Fin k → ℕ) (ha : (∑ j, a j) ≤ n) :
    (∀ t, budget (canonical a n) t = indexBudget a t.val) ∧
    (∀ h : History n k, (∀ t, budget h t = indexBudget a t.val) →
      h = canonical a n ∨
        exponentLexLT (exponent (height h)) (exponent (height (canonical a n)))) := by
  classical
  induction n generalizing a with
  | zero =>
    have hz := count_zero_of_sum_zero (Nat.eq_zero_of_le_zero ha)
    exact ⟨fun t => by simp [budget, indexBudget, hz],
      fun h _ => Or.inl (funext fun t => funext fun x => Fin.elim0 x)⟩
  | succ n ih =>
    by_cases hp : ∃ j, 0 < a j
    · let s : Finset (Fin k) := Finset.univ.filter (fun j => 0 < a j)
      have hs : s.Nonempty := by simpa [s, Finset.Nonempty] using hp
      let l := s.max' hs
      have hl : 0 < a l := (Finset.mem_filter.mp (Finset.max'_mem s hs)).2
      have habove (j : Fin k) (hj : l < j) : a j = 0 := by
        by_contra h
        exact (not_le_of_gt hj) (Finset.le_max' s j (by simp [s, Nat.pos_of_ne_zero h]))
      let a' := removeCount a l
      have hsum : (∑ j, a j) = (∑ j, a' j) + 1 := by
        conv_lhs =>
          arg 2
          intro j
          rw [count_decompose a l hl j]
        rw [Finset.sum_add_distrib]
        simp [a']
      obtain ⟨hvalid, hbest⟩ := ih a' (by omega)
      have hrest : (fun t x => canonical a (n + 1) t x.succ) = canonical a' n :=
        funext fun t => funext fun x => canonical_succ a l hl habove t x
      have hfirst : (fun t => canonical a (n + 1) t 0) = fun t => decide (t ≤ l) :=
        funext (canonical_first a l hl habove)
      constructor
      · intro t
        rw [budget_split, hrest, hfirst, cutoff_cost, hvalid, indexBudget_remove a l hl]
        exact Nat.add_comm _ _
      · intro h hh
        have hfalse (j : Fin k) (hj : l < j) (x : Fin (n + 1)) : h j x = false :=
          column_false_of_budget_zero ((hh j).trans
            (indexBudget_zero_above a j fun u hu => habove u (hj.trans_le hu))) x
        have hcap (j : Fin k) : bit (h j 0) ≤ (if j.val < l.val + 1 then 1 else 0) := by
          by_cases hj : j ≤ l
          · cases h j 0 <;> simp [bit, show j.val < l.val + 1 by omega]
          · have hj' := lt_of_not_ge hj
            simp [hfalse j hj', bit, show ¬j.val < l.val + 1 by omega]
        by_cases he : (fun t => h t 0) = fun t => decide (t ≤ l)
        · let h' : History n k := fun j x => h j x.succ
          have hh' (t : Fin k) : budget h' t = indexBudget a' t.val := by
            have heq := hh t
            rw [budget_split, he, cutoff_cost, indexBudget_remove a l hl] at heq
            change costWeight t.val l.val + budget h' t =
                indexBudget a' t.val + costWeight t.val l.val at heq
            omega
          rcases hbest h' hh' with he' | ⟨x, hx, hlt⟩
          · left
            funext t y
            refine Fin.cases ?_ (fun z => ?_) y
            · exact (congrFun he t).trans (congrFun hfirst t).symm
            · exact (congrFun (congrFun he' t) z).trans (congrFun (congrFun hrest t) z).symm
          · right
            refine ⟨x.succ, ?_, ?_⟩
            · intro y hy
              refine Fin.cases ?_ (fun z => ?_) y hy
              · intro _
                have hb (t : Fin k) := (congrFun he t).trans (congrFun hfirst t).symm
                simp only [exponent_apply, height, hb]
              · intro hz
                have hz' : z < x := Fin.succ_lt_succ_iff.mp hz
                simpa only [exponent_apply, h', height_restrict, ← hrest] using hx z hz'
            · simpa only [exponent_apply, h', height_restrict, ← hrest] using hlt
        · have hsumlt : (∑ j, bit (h j 0)) <
              ∑ j : Fin k, if j.val < l.val + 1 then 1 else 0 := by
            have hex : ∃ j : Fin k, bit (h j 0) < (if j.val < l.val + 1 then 1 else 0) := by
              by_contra! hle
              apply he
              funext j
              have hhj := le_antisymm (hcap j) (hle j)
              have hiff : j.val < l.val + 1 ↔ j ≤ l := Nat.lt_succ_iff
              simp only [hiff] at hhj
              by_cases hj : j ≤ l <;> cases hb : h j 0 <;>
                simp [hj, hb, bit] at hhj ⊢
            obtain ⟨j, hj⟩ := hex
            exact Finset.sum_lt_sum (fun j _ => hcap j) ⟨j, Finset.mem_univ j, hj⟩
          right
          refine ⟨0, by simp, ?_⟩
          simp only [exponent_apply]
          apply Nat.pow_lt_pow_right (by decide : 1 < 2)
          change (∑ j, bit (h j 0)) < ∑ j, bit (canonical a (n + 1) j 0)
          have hb (j : Fin k) : canonical a (n + 1) j 0 = decide (j ≤ l) :=
            congrFun hfirst j
          simp only [hb, bit, decide_eq_true_eq]
          simpa only [Nat.lt_succ_iff, Fin.val_fin_le, bit] using hsumlt
    · have hz (j : Fin k) : a j = 0 := by
        by_contra hj
        exact hp ⟨j, Nat.pos_of_ne_zero hj⟩
      have hb (t : ℕ) : indexBudget a t = 0 := by simp [indexBudget, hz]
      constructor
      · intro t
        simp [hb, budget, columnCost, canonical_of_zero hz]
      · intro h hh
        left
        funext t x
        exact (column_false_of_budget_zero ((hh t).trans (hb t.val)) x).trans
          (canonical_of_zero hz t x).symm

private theorem tailCount_antitone {k : ℕ} (a : Fin k → ℕ) :
    Antitone (tailCount a) := by
  intro t u htu
  apply Finset.sum_le_sum
  intro j _
  by_cases h : u ≤ j
  · simp [h, htu.trans h]
  · simp [h]

private theorem height_le_length {n k : ℕ} (h : History n k) (x : Fin n) :
    height h x ≤ k := by
  calc
    _ ≤ ∑ _ : Fin k, 1 := Finset.sum_le_sum (fun t _ => by cases h t x <;> decide)
    _ = _ := by simp

private theorem height_canonical_threshold {n k : ℕ} (a : Fin k → ℕ)
    (t : Fin k) (x : Fin n) :
    t.val < height (canonical a n) x ↔ x.val < tailCount a t := by
  constructor
  · intro ht
    by_contra hf
    have hbound : height (canonical a n) x ≤ t.val := by
      calc
        _ ≤ ∑ j : Fin k, if j.val < t.val then 1 else 0 := by
          apply Finset.sum_le_sum
          intro j _
          by_cases hj : j < t
          · simp [canonical, bit, hj]; split <;> omega
          · have hz := not_lt_of_ge ((tailCount_antitone a (le_of_not_gt hj)).trans
                (Nat.le_of_not_gt hf))
            simp [canonical, bit, hj, hz]
        _ = _ := by rw [sum_prefix, min_eq_right (Nat.le_of_lt t.isLt)]
    omega
  · intro ht
    have hbound : t.val + 1 ≤ height (canonical a n) x := by
      calc
        _ = ∑ j : Fin k, if j.val < t.val + 1 then 1 else 0 := by
          rw [sum_prefix, min_eq_right (by omega)]
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro j _
          by_cases hj : j ≤ t
          · simp [canonical, bit, hj, ht.trans_le (tailCount_antitone a hj)]
          · simp [hj]
    omega

open private paddedEntry_recurrence sum_differences_range from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Partitions

/-- The contribution from an index above the current step is twice its
contribution at the next step. -/
private theorem costWeight_succ (t j : ℕ) :
    costWeight t j = (if j = t then 1 else 0) + 2 * costWeight (t + 1) j := by
  rcases lt_trichotomy j t with h | rfl | h
  · simp [costWeight, h.ne, Nat.not_le_of_lt h, show ¬t + 1 ≤ j by omega]
  · simp [costWeight]
  · have hsub : j - t = (j - (t + 1)) + 1 := by omega
    simp [costWeight, Nat.le_of_lt h, h.ne', show t + 1 ≤ j by omega, hsub, pow_succ,
      Nat.mul_comm]

private theorem indexBudget_padded (i : AdmissibleSequence) (t : ℕ) :
    indexBudget (fun j : Fin i.val.length => differences i j.val) t = paddedEntry i.val t := by
  let a : Fin i.val.length → ℕ := fun j => differences i j.val
  suffices h : ∀ d t, i.val.length ≤ t + d → indexBudget a t = paddedEntry i.val t by
    exact h i.val.length t (by omega)
  intro d
  induction d with
  | zero =>
    intro t ht
    rw [paddedEntry_eq_zero (by omega)]
    exact Finset.sum_eq_zero fun j _ => by
      simp [costWeight, show ¬t ≤ j.val by omega]
  | succ d ih =>
    intro t ht
    by_cases hlt : t < i.val.length
    · let j₀ : Fin i.val.length := ⟨t, hlt⟩
      have hstep : indexBudget a t = a j₀ + 2 * indexBudget a (t + 1) := by
        unfold indexBudget
        simp_rw [costWeight_succ t, Nat.add_mul, Finset.sum_add_distrib, Nat.mul_assoc,
          ← Finset.mul_sum]
        congr 1
        have hterm (j : Fin i.val.length) :
            (if j.val = t then 1 else 0) * a j = if j = j₀ then a j else 0 := by
          have hj : j.val = j₀.val ↔ j = j₀ := Fin.ext_iff.symm
          change (if j.val = j₀.val then 1 else 0) * a j = _
          simp [hj, ite_mul]
        simp_rw [hterm]
        simp
      rw [hstep, ih (t + 1) (by omega)]
      exact (paddedEntry_recurrence i t).symm
    · rw [paddedEntry_eq_zero (by omega)]
      exact Finset.sum_eq_zero fun j _ => by
        simp [costWeight, show ¬t ≤ j.val by omega]

private theorem differenceTail_range (i : AdmissibleSequence) (t : ℕ) :
    differenceTail i t = ∑ j ∈ Finset.range i.val.length, if t ≤ j then differences i j else 0 := by
  let w : ℕ → ℕ := fun j => if t ≤ j then 1 else 0
  change (differences i).sum (fun k a => if t ≤ k then a else 0) = _
  simpa only [w, ite_mul, one_mul, zero_mul] using sum_differences_range i w

private theorem differenceTail_fin (i : AdmissibleSequence) (t : Fin i.val.length) :
    differenceTail i t.val = tailCount (fun j : Fin i.val.length => differences i j.val) t := by
  rw [differenceTail_range, tailCount]
  change _ = ∑ j : Fin i.val.length, (fun j : ℕ => if t.val ≤ j then differences i j else 0) j.val
  exact (Fin.sum_univ_eq_sum_range
    (fun j : ℕ => if t.val ≤ j then differences i j else 0) i.val.length).symm

private theorem differenceTail_zero (i : AdmissibleSequence) (t : ℕ) (ht : i.val.length ≤ t) :
    differenceTail i t = 0 := by
  rw [differenceTail_range]
  apply Finset.sum_eq_zero
  intro j hj
  have hj' := Finset.mem_range.mp hj
  simp [show ¬t ≤ j by omega]

private theorem differenceTail_step (i : AdmissibleSequence) (t : ℕ) :
    differenceTail i t = differences i t + differenceTail i (t + 1) := by
  rw [differenceTail_range, differenceTail_range]
  have h (j : ℕ) : (if t ≤ j then differences i j else 0) =
      (if j = t then differences i j else 0) + (if t + 1 ≤ j then differences i j else 0) := by
    rcases lt_trichotomy j t with hj | rfl | hj
    · simp [hj.ne, show ¬t ≤ j by omega, show ¬t + 1 ≤ j by omega]
    · simp
    · simp [hj.ne', Nat.le_of_lt hj, show t + 1 ≤ j by omega]
  simp_rw [h]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single t]
  · simp
  · intro j _ hj
    simp [hj]
  · intro hn
    have hk : i.val.length ≤ t := by simpa using hn
    simp [paddedEntry_eq_zero hk]

private theorem sum_differences_le_weight (i : AdmissibleSequence) :
    (∑ j : Fin i.val.length, differences i j.val) ≤ weight i := by
  rw [Fin.sum_univ_eq_sum_range, weight_eq_weighted_differences, sum_differences_range]
  apply Finset.sum_le_sum
  intro j _
  have hp : 0 < (2 : ℕ) ^ j := Nat.pow_pos (by decide)
  have hpart : 1 ≤ steenrodPart j := by
    change 1 ≤ 2 ^ (j + 1) - 1
    rw [pow_succ]
    omega
  simpa using Nat.mul_le_mul_right (differences i j) hpart

private theorem differenceTail_le_weight (i : AdmissibleSequence) (t : ℕ) :
    differenceTail i t ≤ weight i := by
  rw [differenceTail_range]
  apply le_trans _ (sum_differences_le_weight i)
  rw [Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum
  intro j _
  split <;> omega

private theorem lex_ne {n : ℕ} {d e : Fin n →₀ ℕ} (h : exponentLexLT d e) :
    d ≠ e := by
  rintro rfl
  obtain ⟨x, _, hx⟩ := h
  exact (lt_irrefl _ hx)

theorem admissibleSquareLeadingMonomial :
    Specs.JointGeometry.GEO13.AdmissibleSquareLeadingMonomial := by
  classical
  intro n i hi
  change weight i ≤ n at hi
  let k := i.val.length
  let a : Fin k → ℕ := fun j => differences i j.val
  let indices : Fin k → ℕ := fun j => paddedEntry i.val j.val
  let h₀ := canonical a n
  let d := exponent (height h₀)
  have hp : ∀ t : Fin k, indexBudget a t.val = indices t :=
    fun t => indexBudget_padded i t.val
  have hlist : List.ofFn indices = i.val := by
    have hi' : indices = fun j : Fin i.val.length => i.val[j.val] := by
      funext j
      simp [indices, Specs.JointGeometry.GEO13.paddedEntry, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem j.isLt]
    rw [hi', List.ofFn_getElem]
  obtain ⟨hvalid, hbest⟩ := best_history n a ((sum_differences_le_weight i).trans hi)
  have hvalid' : budget h₀ = indices := funext fun t => (hvalid t).trans (hp t)
  have hexpand : squareOnProduct n i =
      ∑ h : History n k, if budget h = indices then powers (height h) else 0 := by
    rw [← doubling_expansion, hlist]
    rfl
  refine ⟨d, ?_, ?_, ?_⟩
  · intro x
    refine ⟨⟨height h₀ x, rfl⟩, fun t => ?_⟩
    rw [show d x = 2 ^ height h₀ x from rfl, Nat.pow_le_pow_iff_right (by decide : 1 < 2)]
    by_cases ht : t < k
    · let t' : Fin k := ⟨t, ht⟩
      rw [differenceTail_fin i t']
      exact height_canonical_threshold a t' x
    · rw [differenceTail_zero i t (by omega)]
      have hle := height_le_length h₀ x
      omega
  · rw [hexpand, MvPolynomial.coeff_sum, Fintype.sum_eq_single h₀]
    · simp [hvalid', d, powers_eq_monomial, MvPolynomial.coeff_monomial]
    · intro h hne
      by_cases hb : budget h = indices
      · have hlt := (hbest h (fun t => (congrFun hb t).trans (hp t).symm)).resolve_left hne
        have hne' : exponent (height h) ≠ d := lex_ne hlt
        simp [hb, powers_eq_monomial, MvPolynomial.coeff_monomial, hne']
      · simp [hb]
  · intro e he
    rw [hexpand, MvPolynomial.coeff_sum] at he
    by_contra! h
    apply he
    apply Finset.sum_eq_zero
    intro h' _
    by_cases hb : budget h' = indices
    · have hne : exponent (height h') ≠ e := by
        intro heq
        rcases hbest h' (fun t => (congrFun hb t).trans (hp t).symm) with hh | hh
        · exact h.1 (heq.symm.trans (by rw [hh]))
        · exact h.2 (heq ▸ hh)
      simp [hb, powers_eq_monomial, MvPolynomial.coeff_monomial, hne]
    · simp [hb]

theorem admissibleSquareLeadingMonomialsDistinct :
    Specs.JointGeometry.GEO13.AdmissibleSquareLeadingMonomialsDistinct := by
  intro n q i i' hqn hi hi' d d' hd hd' hne hEq
  subst d'
  change weight i = q at hi
  change weight i' = q at hi'
  have htail (t : ℕ) : differenceTail i t = differenceTail i' t := by
    have hleft := (differenceTail_le_weight i t).trans (hi ▸ hqn)
    have hright := (differenceTail_le_weight i' t).trans (hi' ▸ hqn)
    by_contra h
    rcases lt_or_gt_of_ne h with hlt | hgt
    · let x : Fin n := ⟨differenceTail i t, hlt.trans_le hright⟩
      have hx : x.val < differenceTail i t :=
        ((hd.1 x).2 t).mp (((hd'.1 x).2 t).mpr hlt)
      exact (lt_irrefl _ hx)
    · let x : Fin n := ⟨differenceTail i' t, hgt.trans_le hleft⟩
      have hx : x.val < differenceTail i' t :=
        ((hd'.1 x).2 t).mp (((hd.1 x).2 t).mpr hgt)
      exact (lt_irrefl _ hx)
  apply hne
  apply differences_bijective.injective
  ext t
  have h₁ := differenceTail_step i t
  have h₂ := differenceTail_step i' t
  rw [htail, htail] at h₁
  change differences i t = differences i' t
  omega

end JointGeometry.GEO13
