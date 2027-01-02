import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.CantorCodes
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.Pack

namespace PC2D1.FND04.Cantor
open Pack

section
variable {α : Type} [Primcodable α] {t : α → Table} {x y : α → ℕ}

private theorem lookupPR (ht : Primrec t) (hx : Primrec x) (hy : Primrec y) :
    Primrec (fun i => lookup (t i) (x i) (y i)) :=
  (Primrec.list_getD (false,false,0)).comp ((Primrec.list_getD []).comp ht hx) hy

private theorem stepPR (ht : Primrec t) (hx : Primrec x) (hy : Primrec y) :
    Primrec (fun i => step (t i) (x i) (y i)) := by
  have l := decodePR.1.comp hx
  have r := decodePR.2.comp hx
  have u := decodePR.1.comp r
  have z : Primrec (fun _ : α => 0) := .const 0
  have h := lookupPR ht r z
  refine Primrec.pair ?_ (Primrec.pair ?_ ?_)
  · exact Primrec.ite (Primrec.eq.comp hx z) (Primrec.eq.comp hy z).not.decide
      (Primrec.ite (Primrec.eq.comp hy z) (.const false)
        (Primrec.or.comp (Primrec.fst.comp (lookupPR ht l (decodePR.1.comp hy)))
          (Primrec.and.comp (Primrec.eq.comp l (decodePR.1.comp hy)).decide
            (Primrec.fst.comp (lookupPR ht r (decodePR.2.comp hy))))))
  · exact Primrec.ite (Primrec.eq.comp hx z) (.const true)
      (Primrec.and.comp (Primrec.and.comp
        (Primrec.and.comp (Primrec.eq.comp (packPR.comp l r) hx).decide
          (Primrec.fst.comp (Primrec.snd.comp (lookupPR ht l z))))
        (Primrec.fst.comp (Primrec.snd.comp h)))
        (Primrec.or.comp (Primrec.or.comp (Primrec.eq.comp r z).decide
          (Primrec.eq.comp u l).decide) (Primrec.fst.comp (lookupPR ht u l))))
  · exact Primrec.ite (Primrec.eq.comp hx z) z
      (Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp h)))
end

theorem effective : Spec.effective := by
  have ht : Primrec table := by
    apply Primrec.nat_rec₁
    change Primrec (fun p : ℕ × Table => build (p.1+1) p.2)
    have h : Primrec (fun p : ℕ × Table => List.range (p.1+1+1)) :=
      Primrec.list_range.comp (Primrec.succ.comp (Primrec.succ.comp .fst))
    exact Primrec.list_map h (Primrec.list_map (h.comp .fst)
      (stepPR (Primrec.snd.comp (Primrec.fst.comp .fst)) (Primrec.snd.comp .fst) .snd).to₂).to₂
  have h := lookupPR ht .id (.const 0)
  exact ⟨ht, Primrec.fst.comp (Primrec.snd.comp h), Primrec.snd.comp (Primrec.snd.comp h),
    (Primrec.fst.comp (lookupPR (ht.comp Primrec.nat_add) .fst .snd)).to₂⟩

private theorem readMap {α : Type} (f : ℕ → α) (d : α) {x n : ℕ} (hx : x ≤ n) :
    ((List.range (n+1)).map f).getD x d = f x := by
  simp [List.getD, List.getElem?_map, List.getElem?_eq_getElem (show x < (List.range (n+1)).length by simp; omega)]

private theorem readTable {n x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) :
    lookup (table n) x y = step (table (n-1)) x y := by
  cases n with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hx
    obtain rfl := Nat.eq_zero_of_le_zero hy
    rfl
  | succ n =>
    change lookup (build (n+1) (table n)) x y = step (table n) x y
    unfold lookup build
    rw [readMap _ _ hx, readMap _ _ hy]

private theorem children (x : ℕ) : left x ≤ x-1 ∧ right x ≤ x-1 := by
  by_cases e : ∃ a b, pack a b = x
  · obtain ⟨a,b,rfl⟩ := e
    rw [(decode a b).1, (decode a b).2]
    have := bounds a b
    omega
  · push Not at e
    rw [(fallback x e).1, (fallback x e).2]
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩

private theorem agree (n m x y : ℕ) (hx : x ≤ n) (hy : y ≤ n)
    (hx' : x ≤ m) (hy' : y ≤ m) :
    lookup (table n) x y = lookup (table m) x y := by
  rw [readTable hx hy, readTable hx' hy']
  by_cases e : x = 0
  · simp [step, e]
  have X := children x
  have Y := children y
  have U := children (right x)
  have ih (a b : ℕ) (ha : a ≤ x-1) (hb : b ≤ x-1 ∨ b ≤ y-1) :
      lookup (table (n-1)) a b = lookup (table (m-1)) a b :=
    agree (n-1) (m-1) a b (by omega) (by omega) (by omega) (by omega)
  unfold step
  rw [ih (left x) (left y) X.1 (.inr Y.1), ih (right x) (right y) X.2 (.inr Y.2),
      ih (left x) 0 X.1 (.inl (Nat.zero_le _)), ih (right x) 0 X.2 (.inl (Nat.zero_le _)),
      ih (left (right x)) (left x) (by omega) (.inl X.1)]
termination_by n
decreasing_by omega

private theorem uniform (n x y : ℕ) (hx : x ≤ n) (hy : y ≤ n) :
    (lookup (table n) x y).2 = (lookup (table x) x 0).2 := by
  rw [readTable hx hy, readTable (le_refl x) (Nat.zero_le _)]
  by_cases e : x = 0
  · simp [step, e]
  have X := children x
  have U := children (right x)
  have ih (a b : ℕ) (ha : a ≤ x-1) (hb : b ≤ x-1) :
      lookup (table (n-1)) a b = lookup (table (x-1)) a b :=
    agree _ _ _ _ (by omega) (by omega) ha hb
  simp only [step, ih (left x) 0 X.1 (Nat.zero_le _), ih (right x) 0 X.2 (Nat.zero_le _),
    ih (left (right x)) (left x) (by omega) X.1]

theorem stable : Spec.stable := by
  intro n x y hx hy
  apply Prod.ext
  · change (lookup (table n) x y).1 = (lookup (table (x+y)) x y).1
    exact congrArg Prod.fst (agree n (x+y) x y hx hy (by omega) (by omega))
  · exact uniform n x y hx hy

theorem zero : Spec.zero := by
  exact ⟨rfl, rfl⟩

private theorem evalStep {x y n : ℕ} (hx : x ≤ n) (hy : y ≤ n) :
    (less x y, valid x, length x) = step (table n) x y := by
  rw [← stable (n+1) x y (by omega) (by omega), readTable (show x ≤ n+1 by omega)
    (show y ≤ n+1 by omega), Nat.add_sub_cancel]

private theorem pos (a b : ℕ) : pack a b ≠ 0 := by
  have := bounds a b
  omega

theorem cell : Spec.cell := by
  intro a t
  have h := congrArg (fun p : Entry => p.2.1) (evalStep (le_refl (pack a t)) (Nat.zero_le _))
  have A := (bounds a t).1.le
  have T := (bounds a t).2.le
  have L : left t ≤ pack a t := by have := children t; omega
  simp only [step, pos, ↓reduceIte, (decode a t).1, (decode a t).2,
    stable _ _ _ A (Nat.zero_le _), stable _ _ _ T (Nat.zero_le _), stable _ _ _ L A] at h
  unfold Term Le Lt
  rw [h]
  simp [and_assoc, or_assoc]

theorem reject : Spec.reject := by
  intro x ne bad
  have h := congrArg (fun p : Entry => p.2.1) (evalStep (le_refl x) (Nat.zero_le _))
  simp [step, ne, bad] at h
  simp [Term, h]

theorem length_pack (a t : ℕ) : length (pack a t) = length t + 1 := by
  have h := congrArg (fun p : Entry => p.2.2) (evalStep (le_refl (pack a t)) (Nat.zero_le _))
  simpa only [step, pos, ↓reduceIte, (decode a t).2,
    stable _ _ _ (bounds a t).2.le (Nat.zero_le _)] using h

theorem size : Spec.size := by
  intro xs
  induction xs with
  | nil => exact zero.2
  | cons a xs ih =>
    change length (pack a (payload xs)) = xs.length + 1
    rw [length_pack, ih]

theorem term_payload (xs : List ℕ) : Term (payload xs) ↔ Sorted xs := by
  induction xs with
  | nil => exact iff_of_true zero.1 (by simp [Sorted])
  | cons a xs ih =>
    change Term (pack a (payload xs)) ↔ _
    rw [cell, ih]
    cases xs with
    | nil => simp [Sorted, payload]
    | cons b bs =>
      change (Term a ∧ Sorted (b :: bs) ∧
        (pack b (payload bs) = 0 ∨ Le (left (pack b (payload bs))) a)) ↔ _
      rw [(decode b (payload bs)).1]
      simp only [Sorted, pos, false_or, List.forall_mem_cons, List.isChain_cons_cons]
      tauto

theorem terms : Spec.terms := by
  intro x
  constructor
  · intro h
    have aux (k : ℕ) (hk : Term k) : ∃ xs, payload xs = k := by
      induction k using Nat.strong_induction_on with
      | h k ih =>
        by_cases e : k = 0
        · exact ⟨[], e.symm⟩
        by_cases p : ∃ a t, pack a t = k
        · obtain ⟨a,t,rfl⟩ := p
          obtain ⟨xs,rfl⟩ := ih t (bounds a t).2 ((cell a t).mp hk).2.1
          exact ⟨a :: xs, rfl⟩
        · push Not at p
          exact (reject k e p hk).elim
    obtain ⟨xs,rfl⟩ := aux x h
    exact ⟨xs,rfl,(term_payload xs).mp h⟩
  · rintro ⟨xs,rfl,h⟩
    exact (term_payload xs).mpr h

theorem lt_pack (a t b u : ℕ) :
    Lt (pack a t) (pack b u) ↔ Lt a b ∨ a = b ∧ Lt t u := by
  let n := pack a t + pack b u
  have A := bounds a t
  have B := bounds b u
  have h := congrArg Prod.fst (evalStep (x := pack a t) (y := pack b u) (n := n)
    (by unfold n; omega) (by unfold n; omega))
  simp only [step, pos, ↓reduceIte, (decode a t).1, (decode b u).1, (decode a t).2,
    (decode b u).2, stable n a b (by unfold n; omega) (by unfold n; omega),
    stable n t u (by unfold n; omega) (by unfold n; omega)] at h
  simp [Lt, h]

theorem lex : Spec.lex := by
  intro xs
  induction xs with
  | nil =>
    intro ys
    have h := congrArg Prod.fst (evalStep (Nat.zero_le (payload ys)) (le_refl _))
    change Lt 0 (payload ys) ↔ _
    simp only [step, ↓reduceIte] at h
    unfold Lt
    rw [h, decide_eq_true_eq]
    cases ys with
    | nil => exact ⟨fun e => (e rfl).elim, fun e => by cases e⟩
    | cons b ys => exact iff_of_true (pos b (payload ys)) .nil
  | cons a xs ih =>
    intro ys
    cases ys with
    | nil =>
      have h := congrArg Prod.fst (evalStep (le_refl (pack a (payload xs))) (Nat.zero_le _))
      simp only [step, pos, ↓reduceIte] at h
      change less (pack a (payload xs)) 0 = true ↔ _
      rw [h]
      constructor <;> intro e <;> cases e
    | cons b ys =>
      change Lt (pack a (payload xs)) (pack b (payload ys)) ↔ _
      rw [lt_pack, ih]
      constructor
      · rintro (h | ⟨rfl,h⟩)
        · exact .rel h
        · exact .cons h
      · intro h
        cases h with
        | rel h => exact .inl h
        | cons h => exact .inr ⟨rfl,h⟩

end PC2D1.FND04.Cantor
