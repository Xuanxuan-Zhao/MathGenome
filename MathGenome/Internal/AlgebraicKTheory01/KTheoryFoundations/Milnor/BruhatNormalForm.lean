import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Milnor.BruhatNormalForm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Bruhat factorization over a field. -/

noncomputable section

namespace KTheoryFoundations.Bruhat

open Specs.Bruhat Matrix
open scoped BigOperators

variable {F : Type*} [Field F] {n : ℕ}

private theorem root_lt (α : SimpleRoot n) : α.row < α.col := by
  have := α.adjacent
  change (α.row : ℕ) < (α.col : ℕ)
  omega

private theorem no_between (α : SimpleRoot n) (k : Fin n)
    (hl : α.row ≤ k) (hr : k ≤ α.col) : k = α.row ∨ k = α.col := by
  have := α.adjacent
  simp only [Fin.le_iff_val_le_val, Fin.ext_iff] at *
  omega

private theorem upper_one : Upper (1 : Mat F n) := by
  refine ⟨fun i j hij => ?_, fun i => by simp⟩
  simp [hij.ne']

private theorem upper_diag_mul {a b : Mat F n} (ha : a.IsUpperTriangular)
    (hb : b.IsUpperTriangular) (i : Fin n) : (a * b) i i = a i i * b i i := by
  classical
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro k _ hki
    rcases lt_or_gt_of_ne hki with h | h
    · rw [ha h, zero_mul]
    · rw [hb h, mul_zero]
  · simp

private theorem upper_mul {a b : Mat F n} (ha : Upper a) (hb : Upper b) : Upper (a * b) :=
  ⟨(show (a * b).IsUpperTriangular from
      Matrix.BlockTriangular.mul (b := id) (M := a) (N := b) ha.1 hb.1),
    fun i => by rw [upper_diag_mul ha.1 hb.1, ha.2, hb.2, mul_one]⟩

private theorem upper_det {a : Mat F n} (ha : Upper a) : a.det = 1 := by
  rw [det_of_isUpperTriangular ha.1]
  simp [ha.2]

private theorem upper_inv {a : Mat F n} (ha : Upper a) : Upper a⁻¹ := by
  have hd : IsUnit a.det := by simp [upper_det ha]
  let := a.invertibleOfIsUnitDet hd
  have ht : a⁻¹.IsUpperTriangular := blockTriangular_inv_of_blockTriangular ha.1
  refine ⟨ht, fun i => ?_⟩
  have e := upper_diag_mul ha.1 ht i
  rwa [mul_nonsing_inv a hd, Matrix.one_apply_eq, ha.2, one_mul, eq_comm] at e

private theorem upper_mul_inv {a : Mat F n} (ha : Upper a) : a * a⁻¹ = 1 :=
  mul_nonsing_inv _ (by simp [upper_det ha])

private theorem upper_inv_mul {a : Mat F n} (ha : Upper a) : a⁻¹ * a = 1 :=
  nonsing_inv_mul _ (by simp [upper_det ha])

private theorem upper_transvection {i j : Fin n} (h : i < j) (t : F) :
    Upper (transvection i j t) := by
  refine ⟨blockTriangular_transvection (b := id) h.le t, ?_⟩
  intro k
  have hh : ¬ (i = k ∧ j = k) := fun e => h.ne (e.1.trans e.2.symm)
  simp [transvection, hh]

private theorem simple_entry_mul (α : SimpleRoot n) {a b : Mat F n}
    (ha : Upper a) (hb : Upper b) :
    (a * b) α.row α.col = a α.row α.col + b α.row α.col := by
  classical
  rw [Matrix.mul_apply, ← Finset.sum_subset
    (show ({α.row, α.col} : Finset (Fin n)) ⊆ Finset.univ from Finset.subset_univ _)]
  · rw [Finset.sum_pair (root_lt α).ne, ha.2, hb.2, one_mul, mul_one, add_comm]
  · intro k _ hk
    by_cases hl : k < α.row
    · rw [ha.1 _ _ hl, zero_mul]
    by_cases hr : α.col < k
    · rw [hb.1 _ _ hr, mul_zero]
    rcases no_between α k (le_of_not_gt hl) (le_of_not_gt hr) with h | h
    · exact (hk (by simp [h])).elim
    · exact (hk (by simp [h])).elim

private theorem monomial_apply (m : Monomial F n) (i j : Fin n) :
    m.matrix i j = if i = m.perm j then (m.weight j : F) else 0 := rfl

private theorem mul_monomial_apply (a : Mat F n) (m : Monomial F n) (i j : Fin n) :
    (a * m.matrix) i j = a i (m.perm j) * m.weight j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (m.perm j)]
  · simp [monomial_apply]
  · intro k _ hk
    simp [monomial_apply, hk]
  · simp

private theorem monomial_mul_apply (m : Monomial F n) (a : Mat F n) (i j : Fin n) :
    (m.matrix * a) i j = (m.weight (m.perm.symm i) : F) * a (m.perm.symm i) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (m.perm.symm i)]
  · simp [monomial_apply]
  · intro k _ hk
    have h : i ≠ m.perm k := fun e => hk ((m.perm.symm_apply_eq.mpr e).symm)
    simp [monomial_apply, h]
  · simp

theorem monomialProduct : MonomialProduct := by
  intro F _ n m k
  ext i j
  rw [mul_monomial_apply]
  change (if i = m.perm (k.perm j) then (↑(m.weight (k.perm j) * k.weight j) : F) else 0) =
    m.matrix i (k.perm j) * ↑(k.weight j)
  by_cases h : i = m.perm (k.perm j) <;> simp [monomial_apply, h]

private theorem matrix_monomial_mul (m k : Monomial F n) :
    (m.mul k).matrix = m.matrix * k.matrix := monomialProduct m k

private theorem diagonal_matrix (d : Fin n → Fˣ) :
    (Monomial.diagonal d).matrix = Matrix.diagonal (fun j => (d j : F)) := by
  ext i j
  by_cases h : i = j <;> simp [monomial_apply, Monomial.diagonal, h]

theorem monomialFaithful : MonomialFaithful := by
  intro F _ n m k eq
  have hp : m.perm = k.perm := by
    apply Equiv.ext
    intro j
    have h := congrArg (fun a : Mat F n => a (m.perm j) j) eq
    by_contra hh
    simp [monomial_apply, hh] at h
  have hd : m.weight = k.weight := by
    funext j
    apply Units.ext
    simpa [monomial_apply, hp] using congrArg (fun a : Mat F n => a (m.perm j) j) eq
  cases m
  cases k
  simp_all

private theorem same_monomial {a b : Mat F n} (ha : Upper a) (hb : Upper b)
    {m k : Monomial F n} (eq : a * m.matrix = k.matrix * b) : m = k := by
  have hp : ∀ j, k.perm j ≤ m.perm j := by
    intro j
    have h := congrArg (fun x : Mat F n => x (k.perm j) j) eq
    simp only [mul_monomial_apply, monomial_mul_apply, Equiv.symm_apply_apply,
      hb.2, mul_one] at h
    by_contra hn
    rw [ha.1 _ _ (lt_of_not_ge hn), zero_mul] at h
    exact Units.ne_zero _ h.symm
  have hperm : k.perm = m.perm := by
    apply Equiv.ext
    intro j
    by_contra hn
    have ht : ∑ i, ((k.perm i : Fin n) : ℕ) < ∑ i, ((m.perm i : Fin n) : ℕ) :=
      Finset.sum_lt_sum (fun i _ => hp i) ⟨j, Finset.mem_univ _, lt_of_le_of_ne (hp j) (fun e => hn (Fin.ext e))⟩
    rw [Equiv.sum_comp k.perm (fun i : Fin n => (i : ℕ)),
      Equiv.sum_comp m.perm (fun i : Fin n => (i : ℕ))] at ht
    exact (lt_irrefl _) ht
  apply monomialFaithful
  have he : k.weight = m.weight := by
    funext j
    apply Units.ext
    have h := congrArg (fun x : Mat F n => x (k.perm j) j) eq
    simpa [mul_monomial_apply, monomial_mul_apply, hperm, ha.2, hb.2, eq_comm] using h
  ext i j
  simp [monomial_apply, hperm, he]

private theorem cell_unique {g : Mat F n} {m k : Monomial F n}
    (hm : Cell g m) (hk : Cell g k) : m = k := by
  obtain ⟨a,b,ha,hb,rfl⟩ := hm
  obtain ⟨c,d,hc,hd,he⟩ := hk
  apply same_monomial (upper_mul (upper_inv hc) ha) (upper_mul hd (upper_inv hb))
  calc
    (c⁻¹ * a) * m.matrix = c⁻¹ * (a * m.matrix * b) * b⁻¹ := by
      simp [Matrix.mul_assoc, upper_mul_inv hb]
    _ = k.matrix * (d * b⁻¹) := by
      rw [he]
      simp [← Matrix.mul_assoc, upper_inv_mul hc]

theorem unipotentUpdate : UnipotentUpdate := by
  intro F _ n a b g m ha hb hg
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨c,d,hc,hd,rfl⟩ := hg
    exact ⟨a*c,d*b,upper_mul ha hc,upper_mul hd hb, by simp [Matrix.mul_assoc]⟩
  · rintro α u ⟨c,d,hc,hd,rfl,rfl⟩
    exact ⟨c,d*b,hc,upper_mul hd hb,by simp [Matrix.mul_assoc],rfl⟩
  · rintro β v ⟨c,d,hc,hd,rfl,rfl⟩
    exact ⟨a*c,d,upper_mul ha hc,hd,by simp [Matrix.mul_assoc],rfl⟩

private def conjugate (m : Monomial F n) (a : Mat F n) : Mat F n :=
  Matrix.of fun i j => (m.weight (m.perm.symm i) : F) *
    a (m.perm.symm i) (m.perm.symm j) / (m.weight (m.perm.symm j) : F)

private theorem conjugate_mul (m : Monomial F n) (a : Mat F n) :
    conjugate m a * m.matrix = m.matrix * a := by
  ext i j
  simp only [mul_monomial_apply, monomial_mul_apply, conjugate, of_apply, Equiv.symm_apply_apply]
  exact div_mul_cancel₀ _ (Units.ne_zero _)

theorem diagonalUpdate : DiagonalUpdate := by
  intro F _ n g m d
  dsimp only
  rintro ⟨a,b,ha,hb,rfl⟩
  let D := Monomial.diagonal d
  let E := Monomial.diagonal fun j => (d j)⁻¹
  have hd (c : Mat F n) (hc : Upper c) : Upper (conjugate D c) := by
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · simp [conjugate, D, Monomial.diagonal, hc.1 _ _ hij]
    · simp [conjugate, D, Monomial.diagonal, hc.2, Units.ne_zero]
  have he (c : Mat F n) (hc : Upper c) : Upper (conjugate E c) := by
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · simp [conjugate, E, Monomial.diagonal, hc.1 _ _ hij]
    · simp [conjugate, E, Monomial.diagonal, hc.2, Units.ne_zero]
  have move (c : Mat F n) : D.matrix * conjugate E c = c * D.matrix := by
    ext i j
    simp only [monomial_mul_apply, mul_monomial_apply, D, E, conjugate, Monomial.diagonal,
      Equiv.refl_symm, Equiv.refl_apply, of_apply, Units.val_inv_eq_inv_val]
    field_simp [Units.ne_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨conjugate D a,b,hd a ha,hb,?_⟩
    rw [monomialProduct, ← Matrix.mul_assoc (conjugate D a), conjugate_mul]
    simp [D, Matrix.mul_assoc]
  · refine ⟨a,conjugate E b,ha,he b hb,?_⟩
    rw [monomialProduct]
    have hmove := move b
    simp [D, Matrix.mul_assoc, hmove]
  · rintro α u ⟨c,e,hc,he',eq,rfl⟩
    refine ⟨c,conjugate E e,hc,he e he',?_ ,rfl⟩
    rw [eq, monomialProduct]
    simp [Matrix.mul_assoc, show (Monomial.diagonal d).matrix * conjugate E e =
      e * (Monomial.diagonal d).matrix from move e]
  · rintro β v ⟨c,e,hc,he',eq,rfl⟩
    refine ⟨conjugate D c,e,hd c hc,he',?_ ,rfl⟩
    rw [eq, monomialProduct, ← Matrix.mul_assoc (conjugate D c), conjugate_mul]
    simp [D, Matrix.mul_assoc]

theorem coordinateSplitting : CoordinateSplitting := by
  intro F _ n g m α t
  have h := root_lt α
  have hx (r : F) : transvection α.row α.col r α.row α.col = r := by
    simp [transvection, h.ne]
  constructor
  · constructor
    · rintro ⟨a,b,ha,hb,rfl,ht⟩
      let c := a * transvection α.row α.col t
      have hc := upper_mul ha (upper_transvection h t)
      refine ⟨c,b,hc,hb,?_,?_⟩
      · dsimp only [c]
        rw [simple_entry_mul α ha (upper_transvection h t), hx, ht, add_neg_cancel]
      · simp [c, Matrix.mul_assoc, transvection_mul_transvection_same _ _ h.ne]
    · rintro ⟨a,b,ha,hb,hz,rfl⟩
      refine ⟨a * transvection α.row α.col (-t),b,upper_mul ha (upper_transvection h _),hb,rfl,?_⟩
      rw [simple_entry_mul α ha (upper_transvection h _), hz, hx, zero_add, neg_neg]
  · constructor
    · rintro ⟨a,b,ha,hb,rfl,ht⟩
      let c := transvection α.row α.col (-t) * b
      have hc : Upper c := upper_mul (upper_transvection h (-t)) hb
      refine ⟨a,c,ha,hc,?_,?_⟩
      · dsimp only [c]
        rw [simple_entry_mul α (upper_transvection h _) hb, hx, ht, neg_add_cancel]
      · simp [c, ← Matrix.mul_assoc, Matrix.mul_assoc (a * m.matrix),
          transvection_mul_transvection_same _ _ h.ne]
    · rintro ⟨a,b,ha,hb,hz,rfl⟩
      refine ⟨a,transvection α.row α.col t * b,ha,upper_mul (upper_transvection h _) hb,?_,?_⟩
      · rw [Matrix.mul_assoc]
      · rw [simple_entry_mul α (upper_transvection h _) hb, hz, hx, add_zero]

theorem coordinateUniqueness : CoordinateUniqueness := by
  intro F _ n g m α
  have hl := root_lt α
  constructor
  · rintro hn u u' ⟨a,b,ha,hb,eq,rfl⟩ ⟨c,d,hc,hd,eq',rfl⟩
    have ht : m.perm.symm α.col < m.perm.symm α.row :=
      lt_of_le_of_ne (le_of_not_gt hn) (fun e => hl.ne (m.perm.symm.injective e.symm))
    have H : (c⁻¹ * a) * m.matrix = m.matrix * (d * b⁻¹) := by
      calc
        _ = c⁻¹ * (a * m.matrix * b) * b⁻¹ := by simp [Matrix.mul_assoc, upper_mul_inv hb]
        _ = _ := by rw [← eq, eq']; simp [← Matrix.mul_assoc, upper_inv_mul hc]
    have e := congrArg (fun x : Mat F n => x α.row (m.perm.symm α.col)) H
    simp only [mul_monomial_apply, monomial_mul_apply, Equiv.apply_symm_apply] at e
    rw [(upper_mul hd (upper_inv hb)).1 _ _ ht, mul_zero] at e
    have hz := (mul_eq_zero.mp e).resolve_right (Units.ne_zero _)
    have h := simple_entry_mul α hc (upper_mul (upper_inv hc) ha)
    rw [← Matrix.mul_assoc, upper_mul_inv hc, Matrix.one_mul, hz, add_zero] at h
    rw [h]
  · rintro hn v v' ⟨a,b,ha,hb,eq,rfl⟩ ⟨c,d,hc,hd,eq',rfl⟩
    have ht : m.perm α.col < m.perm α.row :=
      lt_of_le_of_ne (le_of_not_gt hn) (fun e => hl.ne (m.perm.injective e.symm))
    have H : (c⁻¹ * a) * m.matrix = m.matrix * (d * b⁻¹) := by
      calc
        _ = c⁻¹ * (a * m.matrix * b) * b⁻¹ := by simp [Matrix.mul_assoc, upper_mul_inv hb]
        _ = _ := by rw [← eq, eq']; simp [← Matrix.mul_assoc, upper_inv_mul hc]
    have e := congrArg (fun x : Mat F n => x (m.perm α.row) α.col) H
    simp only [mul_monomial_apply, monomial_mul_apply, Equiv.symm_apply_apply] at e
    rw [(upper_mul (upper_inv hc) ha).1 _ _ ht, zero_mul] at e
    have hz := (mul_eq_zero.mp e.symm).resolve_left (Units.ne_zero _)
    have h := simple_entry_mul α (upper_mul hd (upper_inv hb)) hb
    rw [Matrix.mul_assoc, upper_inv_mul hb, Matrix.mul_one, hz, zero_add] at h
    exact h.symm

/-- Insert an isolated pivot at row `p` and column `q`. -/
private def splice (p q : Fin (n+1)) (c : F) (A : Mat F n) : Mat F (n+1) :=
  Matrix.of (p.insertNth (q.insertNth c (fun _ => 0))
    (fun i => q.insertNth 0 (A i)))

@[simp] private theorem splice_pivot (p q : Fin (n+1)) (c : F) (A : Mat F n) :
    splice p q c A p q = c := by simp [splice]

@[simp] private theorem splice_row (p q : Fin (n+1)) (c : F) (A : Mat F n) (j : Fin n) :
    splice p q c A p (q.succAbove j) = 0 := by simp [splice]

@[simp] private theorem splice_column (p q : Fin (n+1)) (c : F) (A : Mat F n) (i : Fin n) :
    splice p q c A (p.succAbove i) q = 0 := by simp [splice]

@[simp] private theorem splice_minor (p q : Fin (n+1)) (c : F) (A : Mat F n) (i j : Fin n) :
    splice p q c A (p.succAbove i) (q.succAbove j) = A i j := by simp [splice]

private theorem splice_mul (p q r : Fin (n+1)) (c d : F) (A B : Mat F n) :
    splice p q c A * splice q r d B = splice p r (c*d) (A*B) := by
  ext i j
  induction i using p.succAboveCases <;> induction j using r.succAboveCases <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succAbove _ q]

private theorem splice_upper (p : Fin (n+1)) {a : Mat F n} (ha : Upper a) :
    Upper (splice p p 1 a) := by
  constructor
  · intro i j h
    induction i using p.succAboveCases <;> induction j using p.succAboveCases
    · exact (lt_irrefl _ h).elim
    · simp
    · simp
    · rw [splice_minor]
      exact ha.1 _ _ ((Fin.strictMono_succAbove p).lt_iff_lt.mp h)
  · intro i
    induction i using p.succAboveCases <;> simp [ha.2]

private def spliceMonomial (p q : Fin (n+1)) (c : Fˣ) (m : Monomial F n) :
    Monomial F (n+1) :=
  ⟨(finSuccEquiv' q).trans ((Equiv.optionCongr m.perm).trans (finSuccEquiv' p).symm),
    q.insertNth c m.weight⟩

private theorem splice_monomial (p q : Fin (n+1)) (c : Fˣ) (m : Monomial F n) :
    (spliceMonomial p q c m).matrix = splice p q (c : F) m.matrix := by
  ext i j
  induction i using p.succAboveCases <;> induction j using q.succAboveCases <;>
    simp [spliceMonomial, monomial_apply, Fin.succAbove_ne, Ne.symm (Fin.succAbove_ne _ _)]

private def clearColumn (p : Fin n) (l : Fin n → F) : Mat F n :=
  1 + Matrix.of fun i j => if j = p then l i else 0

private def clearRow (q : Fin n) (r : Fin n → F) : Mat F n :=
  1 + Matrix.of fun i j => if i = q then r j else 0

private theorem clearColumn_mul (p : Fin n) (l : Fin n → F) (g : Mat F n) (i j : Fin n) :
    (clearColumn p l * g) i j = g i j + l i * g p j := by
  rw [clearColumn, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply,
    Finset.sum_eq_single p]
  · simp
  · intro k _ hk
    simp [hk]
  · simp

private theorem mul_clearRow (q : Fin n) (r : Fin n → F) (g : Mat F n) (i j : Fin n) :
    (g * clearRow q r) i j = g i j + g i q * r j := by
  rw [clearRow, Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, Matrix.mul_apply,
    Finset.sum_eq_single q]
  · simp
  · intro k _ hk
    simp [hk]
  · simp

private theorem clearColumn_upper (p : Fin n) (l : Fin n → F) (hl : ∀ i, ¬ i < p → l i = 0) :
    Upper (clearColumn p l) := by
  constructor
  · intro i j hij
    by_cases h : j = p
    · subst j
      simp [clearColumn, hij.ne', hl i (not_lt_of_gt hij)]
    · simp [clearColumn, hij.ne', h]
  · intro i
    by_cases h : i = p
    · subst i
      simp [clearColumn, hl p (lt_irrefl p)]
    · simp [clearColumn, h]

private theorem clearRow_upper (q : Fin n) (r : Fin n → F) (hr : ∀ j, ¬ q < j → r j = 0) :
    Upper (clearRow q r) := by
  constructor
  · intro i j hij
    by_cases h : i = q
    · subst i
      simp [clearRow, hij.ne', hr j (not_lt_of_gt hij)]
    · simp [clearRow, hij.ne', h]
  · intro i
    by_cases h : i = q
    · subst i
      simp [clearRow, hr q (lt_irrefl q)]
    · simp [clearRow, h]

private theorem cell_exists (g : Mat F n) (hg : g.det ≠ 0) : ∃ m, Cell g m := by
  classical
  induction n with
  | zero =>
    refine ⟨Monomial.diagonal (fun _ => 1), 1, 1, upper_one, upper_one, ?_⟩
    exact Subsingleton.elim _ _
  | succ n ih =>
    let q : Fin (n+1) := 0
    let S := Finset.univ.filter (fun i => g i q ≠ 0)
    have hs : S.Nonempty := by
      by_contra hn
      apply hg
      apply det_eq_zero_of_column_eq_zero q
      intro i
      by_contra h
      exact hn ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
    obtain ⟨p,hp,hmax⟩ := Finset.exists_max_image S id hs
    have hp0 : g p q ≠ 0 := (Finset.mem_filter.mp hp).2
    have hzero (i : Fin (n+1)) (h : p < i) : g i q = 0 := by
      by_contra hi
      exact (not_le_of_gt h) (hmax _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩))
    let l (i : Fin (n+1)) := if i < p then -(g i q / g p q) else 0
    let L := clearColumn p l
    have hL : Upper L :=
      clearColumn_upper p l (fun i h => ite_eq_right h)
    let B := L * g
    have hB (i j : Fin (n+1)) : B i j = g i j + l i * g p j := clearColumn_mul p l g i j
    have hBp : B p q = g p q := by simp [hB,l]
    have hBz (i : Fin (n+1)) (h : i ≠ p) : B i q = 0 := by
      rcases lt_or_gt_of_ne h with hi | hi
      · rw [hB, show l i = -(g i q / g p q) from ite_eq_left hi, neg_mul, div_mul_cancel₀ _ hp0,
          add_neg_cancel]
      · simp [hB, l, not_lt_of_gt hi, hzero i hi]
    let r (j : Fin (n+1)) := if q < j then -(B p j / g p q) else 0
    let R := clearRow q r
    have hR : Upper R :=
      clearRow_upper q r (fun j h => ite_eq_right h)
    let C := B * R
    let E := C.submatrix p.succAbove q.succAbove
    have hC (i j : Fin (n+1)) : C i j = B i j + B i q * r j := mul_clearRow q r B i j
    have hpiv : C p q = g p q := by simp [hC,r,hBp]
    have hcol (i : Fin (n+1)) (hi : i ≠ p) : C i q = 0 := by simp [hC,hBz i hi]
    have hrow (j : Fin (n+1)) (hj : j ≠ q) : C p j = 0 := by
      have hqj : q < j := lt_of_le_of_ne (Fin.zero_le _) hj.symm
      rw [hC, hBp, show r j = -(B p j / g p q) from ite_eq_left hqj, mul_neg,
        mul_comm (g p q), div_mul_cancel₀ _ hp0, add_neg_cancel]
    have hCdet : C.det ≠ 0 := by
      simpa [C, B, det_mul, upper_det hL, upper_det hR] using hg
    have hE : E.det ≠ 0 := by
      intro hz
      apply hCdet
      rw [det_succ_column C q, Finset.sum_eq_single p]
      · simp [show (C.submatrix p.succAbove q.succAbove).det = 0 from hz]
      · intro i _ hi
        simp [hcol i hi]
      · simp
    obtain ⟨m,a,b,ha,hb,he⟩ := ih E hE
    let c := Units.mk0 (g p q) hp0
    have hc : C = splice p q (c : F) E := by
      ext i j
      induction i using p.succAboveCases <;> induction j using q.succAboveCases
      · simpa [c] using hpiv
      · simpa using hrow _ (Fin.succAbove_ne _ _)
      · simpa using hcol _ (Fin.succAbove_ne _ _)
      · rw [splice_minor]; rfl
    have hsE : C = splice p p 1 a * (spliceMonomial p q c m).matrix * splice q q 1 b := by
      rw [splice_monomial, splice_mul, splice_mul, one_mul, mul_one, ← he, ← hc]
    refine ⟨spliceMonomial p q c m, L⁻¹ * splice p p 1 a, splice q q 1 b * R⁻¹,
      upper_mul (upper_inv hL) (splice_upper p ha), upper_mul (splice_upper q hb) (upper_inv hR), ?_⟩
    calc
      g = L⁻¹ * C * R⁻¹ := by
        simp [C, B, Matrix.mul_assoc, upper_mul_inv hR]
        rw [← Matrix.mul_assoc, upper_inv_mul hL, Matrix.one_mul]
      _ = _ := by rw [hsE]; simp only [Matrix.mul_assoc]

theorem uniqueCell : UniqueCell := by
  intro F _ n g
  have hg : (g : Mat F n).det = 1 := g.prop
  obtain ⟨m,hm⟩ := cell_exists (g : Mat F n) (by simp [hg])
  have hd : m.matrix.det = 1 := by
    obtain ⟨a,b,ha,hb,h⟩ := hm
    simpa [h, det_mul, upper_det ha, upper_det hb] using hg
  exact ⟨m,⟨hd,hm⟩,fun _ hk => cell_unique hk.2 hm⟩

/-- The determinant-one monomial representative of the upper unitriangular double coset. -/
def p (g : Matrix.SpecialLinearGroup (Fin n) F) : {m : Monomial F n // m.matrix.det = 1} :=
  ⟨(uniqueCell g).exists.choose, (uniqueCell g).exists.choose_spec.1⟩

theorem p_cell (g : Matrix.SpecialLinearGroup (Fin n) F) :
    Cell (g : Mat F n) (p g).val := (uniqueCell g).exists.choose_spec.2

theorem cell_iff_p (g : Matrix.SpecialLinearGroup (Fin n) F) (m : Monomial F n) :
    Cell (g : Mat F n) m ↔ (p g).val = m :=
  ⟨fun hm => cell_unique (p_cell g) hm, fun h => h ▸ p_cell g⟩

private theorem swap_order (α : SimpleRoot n) (i j : Fin n)
    (hf : ¬ (i = α.row ∧ j = α.col)) (hr : ¬ (i = α.col ∧ j = α.row)) :
    α.swap i < α.swap j ↔ i < j := by
  have h := α.adjacent
  have atRow : α.swap α.row = α.col := Equiv.swap_apply_left _ _
  have atCol : α.swap α.col = α.row := Equiv.swap_apply_right _ _
  have fixed (k : Fin n) (h₁ : k ≠ α.row) (h₂ : k ≠ α.col) : α.swap k = k :=
    Equiv.swap_apply_of_ne_of_ne h₁ h₂
  have above (k : Fin n) (hk : k ≠ α.col) : α.row < k ↔ α.col < k := by
    simp only [Fin.lt_def, Fin.ext_iff] at *
    omega
  have below (k : Fin n) (hk : k ≠ α.row) : k < α.row ↔ k < α.col := by
    simp only [Fin.lt_def, Fin.ext_iff] at *
    omega
  rcases eq_or_ne i α.row with rfl | hi
  · rcases eq_or_ne j α.row with rfl | hj
    · simp [atRow]
    rcases eq_or_ne j α.col with rfl | hj'
    · exact (hf ⟨rfl,rfl⟩).elim
    rw [atRow, fixed j hj hj', above j hj']
  rcases eq_or_ne i α.col with rfl | hi'
  · rcases eq_or_ne j α.row with rfl | hj
    · exact (hr ⟨rfl,rfl⟩).elim
    rcases eq_or_ne j α.col with rfl | hj'
    · simp [atCol]
    rw [atCol, fixed j hj hj', above j hj']
  rw [fixed i hi hi']
  rcases eq_or_ne j α.row with rfl | hj
  · rw [atRow, below i hi]
  rcases eq_or_ne j α.col with rfl | hj'
  · rw [atCol, below i hi]
  rw [fixed j hj hj']

private theorem swap_symm (α : SimpleRoot n) : α.swap.symm = α.swap :=
  Equiv.symm_swap _ _

private theorem simple_conjugate_upper (α : SimpleRoot n) (t : Fˣ) {a : Mat F n}
    (ha : Upper a) (hz : a α.row α.col = 0) : Upper (conjugate (α.w t) a) := by
  have hs : (α.w t).perm.symm = α.swap := swap_symm α
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · have hh : a (α.swap i) (α.swap j) = 0 := by
      by_cases h : j = α.row ∧ i = α.col
      · rcases h with ⟨rfl,rfl⟩
        simpa [SimpleRoot.swap] using hz
      have h' : ¬ (j = α.col ∧ i = α.row) := by
        rintro ⟨rfl,rfl⟩
        exact (lt_asymm (root_lt α) hij)
      exact ha.1 _ _ ((swap_order α j i h h').mpr hij)
    simp [conjugate, hs, hh]
  · simp [conjugate, ha.2, Units.ne_zero]

private theorem root_move (m : Monomial F n) (i j : Fin n) (t : F) :
    m.matrix * transvection i j t =
      transvection (m.perm i) (m.perm j)
        ((m.weight i : F) * t / (m.weight j : F)) * m.matrix := by
  rw [← conjugate_mul]
  congr 1
  ext k l
  have hki : i = m.perm.symm k ↔ m.perm i = k := m.perm.eq_symm_apply
  have hlj : j = m.perm.symm l ↔ m.perm j = l := m.perm.eq_symm_apply
  have hkl : m.perm.symm k = m.perm.symm l ↔ k = l := m.perm.symm.injective.eq_iff
  simp only [conjugate, of_apply, transvection, Matrix.add_apply, Matrix.one_apply,
    Matrix.single_apply, hkl, hki, hlj]
  by_cases h' : m.perm i = k ∧ m.perm j = l
  · rcases h' with ⟨rfl,rfl⟩
    by_cases h : m.perm i = m.perm j
    · have he := m.perm.injective h
      subst j
      simp only [Equiv.symm_apply_apply, ↓reduceIte, and_self]
      field_simp [Units.ne_zero]
    · simp [h]
  · by_cases h : k = l
    · subst l
      simp [h', Units.ne_zero]
    · simp [h', h]

private theorem root_move_back (m : Monomial F n) (i j : Fin n) (t : F) :
    transvection i j t * m.matrix =
      m.matrix * transvection (m.perm.symm i) (m.perm.symm j)
        ((m.weight (m.perm.symm j) : F) * t / (m.weight (m.perm.symm i) : F)) := by
  rw [root_move, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  congr 2
  field_simp [Units.ne_zero]

private theorem left_rank_one (α : SimpleRoot n) (u : F) (hu : u ≠ 0) :
    (α.w (1 : Fˣ)).matrix * transvection α.row α.col (-u) =
      (transvection α.row α.col u⁻¹ * (α.h (Units.mk0 u hu)⁻¹).matrix) *
        transvection α.col α.row (-u⁻¹) := by
  have h := (root_lt α).ne
  ext i j
  by_cases hi : i = α.row <;> by_cases hi' : i = α.col <;>
    by_cases hj : j = α.row <;> by_cases hj' : j = α.col
  all_goals
    first | (exfalso; exact h (hi.symm.trans hi')) |
      (exfalso; exact h (hj.symm.trans hj')) | simp [hi, hi', hj, hj', h, h.symm, mul_transvection_apply_of_ne,
      transvection_mul_apply_of_ne, monomial_apply,
      SimpleRoot.w, SimpleRoot.h, SimpleRoot.swap, Monomial.diagonal, Equiv.swap_apply_def,
      Units.val_inv_eq_inv_val, Units.val_mk0]
  all_goals first | (simp [hu]; done) | (intro e; exact (hj' e.symm).elim)

private theorem right_rank_one (β : SimpleRoot n) (v : F) (hv : v ≠ 0) :
    transvection β.row β.col v * (β.w (-1 : Fˣ)).matrix =
      (transvection β.col β.row v⁻¹ * (β.h (Units.mk0 v hv)).matrix) *
        transvection β.row β.col (-v⁻¹) := by
  have h := (root_lt β).ne
  ext i j
  by_cases hi : i = β.row <;> by_cases hi' : i = β.col <;>
    by_cases hj : j = β.row <;> by_cases hj' : j = β.col
  all_goals
    first | (exfalso; exact h (hi.symm.trans hi')) |
      (exfalso; exact h (hj.symm.trans hj')) | simp [hi, hi', hj, hj', h, h.symm, mul_transvection_apply_of_ne,
      transvection_mul_apply_of_ne, monomial_apply,
      SimpleRoot.w, SimpleRoot.h, SimpleRoot.swap, Monomial.diagonal, Equiv.swap_apply_def,
      Units.val_inv_eq_inv_val, Units.val_mk0]
  all_goals first | (simp [hv]; done) |
    (intro e; exact (hj' e.symm).elim) | (intro e; exact (hj e.symm).elim)

private def pullback (m : Monomial F n) (a : Mat F n) : Mat F n :=
  Matrix.of fun i j => (m.weight j : F) * a (m.perm i) (m.perm j) / (m.weight i : F)

private theorem mul_pullback (m : Monomial F n) (a : Mat F n) :
    m.matrix * pullback m a = a * m.matrix := by
  ext i j
  simp only [monomial_mul_apply, mul_monomial_apply, pullback, of_apply, Equiv.apply_symm_apply]
  field_simp [Units.ne_zero]

private theorem simple_pullback_upper (α : SimpleRoot n) (t : Fˣ) {a : Mat F n}
    (ha : Upper a) (hz : a α.row α.col = 0) : Upper (pullback (α.w t) a) := by
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · have hh : a (α.swap i) (α.swap j) = 0 := by
      by_cases h : j = α.row ∧ i = α.col
      · rcases h with ⟨rfl,rfl⟩
        simpa [SimpleRoot.swap] using hz
      have h' : ¬ (j = α.col ∧ i = α.row) := by
        rintro ⟨rfl,rfl⟩
        exact (lt_asymm (root_lt α) hij)
      exact ha.1 _ _ ((swap_order α j i h h').mpr hij)
    change (↑((α.w t).weight j) : F) * a (α.swap i) (α.swap j) / ↑((α.w t).weight i) = 0
    simp [hh]
  · simp [pullback, ha.2, Units.ne_zero]

private def leftCorrection (α : SimpleRoot n) (m : Monomial F n) (u : F) : Mat F n := by
  classical
  let i := m.perm.symm α.row
  let j := m.perm.symm α.col
  exact if u = 0 then 1 else
    if LeftPositive α m then transvection i j (↑(m.weight j) * (-u) / ↑(m.weight i))
    else transvection j i (↑(m.weight i) * (-u⁻¹) / ↑(m.weight j))

private def rightCorrection (β : SimpleRoot n) (m : Monomial F n) (v : F) : Mat F n := by
  classical
  let i := m.perm β.row
  let j := m.perm β.col
  exact if v = 0 then 1 else
    if RightPositive β m then transvection i j (↑(m.weight β.row) * v / ↑(m.weight β.col))
    else transvection j i (↑(m.weight β.col) * v⁻¹ / ↑(m.weight β.row))

private theorem neg_left {m : Monomial F n} {α : SimpleRoot n} (h : ¬ LeftPositive α m) :
    m.perm.symm α.col < m.perm.symm α.row :=
  lt_of_le_of_ne (le_of_not_gt h) (fun e => (root_lt α).ne (m.perm.symm.injective e.symm))

private theorem neg_right {m : Monomial F n} {β : SimpleRoot n} (h : ¬ RightPositive β m) :
    m.perm β.col < m.perm β.row :=
  lt_of_le_of_ne (le_of_not_gt h) (fun e => (root_lt β).ne (m.perm.injective e.symm))

private theorem upper_leftCorrection (α : SimpleRoot n) (m : Monomial F n) (u : F) :
    Upper (leftCorrection α m u) := by
  classical
  by_cases h : u = 0
  · simp [leftCorrection, h, upper_one]
  by_cases hp : LeftPositive α m
  · simpa [leftCorrection, h, hp] using upper_transvection hp
      (↑(m.weight (m.perm.symm α.col)) * (-u) / ↑(m.weight (m.perm.symm α.row)))
  · simpa [leftCorrection, h, hp] using upper_transvection (neg_left hp)
      (↑(m.weight (m.perm.symm α.row)) * (-u⁻¹) / ↑(m.weight (m.perm.symm α.col)))

private theorem upper_rightCorrection (β : SimpleRoot n) (m : Monomial F n) (v : F) :
    Upper (rightCorrection β m v) := by
  classical
  by_cases h : v = 0
  · simp [rightCorrection, h, upper_one]
  by_cases hp : RightPositive β m
  · simpa [rightCorrection, h, hp] using upper_transvection hp
      (↑(m.weight β.row) * v / ↑(m.weight β.col))
  · simpa [rightCorrection, h, hp] using upper_transvection (neg_right hp)
      (↑(m.weight β.col) * v⁻¹ / ↑(m.weight β.row))

private theorem left_core (α : SimpleRoot n) (m : Monomial F n) (u : F) :
    ∃ c : Mat F n, Upper c ∧
      (α.w (1 : Fˣ)).matrix * transvection α.row α.col (-u) * m.matrix =
        c * (leftPivot α m u).matrix * leftCorrection α m u := by
  classical
  by_cases h : u = 0
  · exact ⟨1, upper_one, by simp [leftPivot, leftCorrection, h, matrix_monomial_mul]⟩
  by_cases hp : LeftPositive α m
  · refine ⟨1, upper_one, ?_⟩
    simp only [leftPivot, leftCorrection, h, hp, ↓reduceDIte, ↓reduceIte, matrix_monomial_mul, Matrix.one_mul]
    rw [Matrix.mul_assoc, root_move_back m α.row α.col, ← Matrix.mul_assoc]
  · refine ⟨transvection α.row α.col u⁻¹, upper_transvection (root_lt α) _, ?_⟩
    simp only [leftPivot, leftCorrection, h, hp, ↓reduceDIte, ↓reduceIte, matrix_monomial_mul]
    rw [left_rank_one α u h, Matrix.mul_assoc (transvection α.row α.col _ * _) (transvection α.col α.row _) m.matrix,
      root_move_back m α.col α.row]
    simp only [Matrix.mul_assoc]

private theorem right_core (β : SimpleRoot n) (m : Monomial F n) (v : F) :
    ∃ c : Mat F n, Upper c ∧
      m.matrix * transvection β.row β.col v * (β.w (-1 : Fˣ)).matrix =
        rightCorrection β m v * (rightPivot β m v).matrix * c := by
  classical
  by_cases h : v = 0
  · exact ⟨1, upper_one, by simp [rightPivot, rightCorrection, h, matrix_monomial_mul]⟩
  by_cases hp : RightPositive β m
  · refine ⟨1, upper_one, ?_⟩
    simp only [rightPivot, rightCorrection, h, hp, ↓reduceDIte, ↓reduceIte, matrix_monomial_mul, Matrix.mul_one]
    rw [root_move, Matrix.mul_assoc]
  · refine ⟨transvection β.row β.col (-v⁻¹), upper_transvection (root_lt β) _, ?_⟩
    simp only [rightPivot, rightCorrection, h, hp, ↓reduceDIte, ↓reduceIte, matrix_monomial_mul]
    rw [Matrix.mul_assoc, right_rank_one β v h, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      root_move, Matrix.mul_assoc _ m.matrix]

private theorem left_factors (α : SimpleRoot n) (m : Monomial F n) (a b : Mat F n)
    (ha : Upper a) (hb : Upper b) :
    let u := -a α.row α.col
    ∃ c, Upper c ∧ Upper (leftCorrection α m u * b) ∧
      (α.w (1 : Fˣ)).matrix * (a * m.matrix * b) =
        c * (leftPivot α m u).matrix * (leftCorrection α m u * b) := by
  dsimp only
  let u := -a α.row α.col
  -- Use the prescribed right factor, so its change can be read off directly.
  let a₀ := a * transvection α.row α.col u
  have ha₀ : Upper a₀ := upper_mul ha (upper_transvection (root_lt α) _)
  have hz : a₀ α.row α.col = 0 := by
    rw [show a₀ = a * transvection α.row α.col u from rfl,
      simple_entry_mul α ha (upper_transvection (root_lt α) _)]
    simp [transvection, (root_lt α).ne, u]
  have hsplit : a = a₀ * transvection α.row α.col (-u) := by
    simp [a₀, Matrix.mul_assoc, transvection_mul_transvection_same _ _ (root_lt α).ne]
  let W := α.w (1 : Fˣ)
  have hmove := conjugate_mul W a₀
  obtain ⟨c,hc,hcore⟩ := left_core α m u
  refine ⟨conjugate W a₀ * c, upper_mul (simple_conjugate_upper α _ ha₀ hz) hc,
    upper_mul (upper_leftCorrection α m u) hb, ?_⟩
  change W.matrix * (a * m.matrix * b) = _
  calc
    _ = (W.matrix * a₀) * (transvection α.row α.col (-u) * m.matrix) * b := by
      rw [hsplit]
      simp only [Matrix.mul_assoc]
    _ = conjugate W a₀ * (W.matrix * transvection α.row α.col (-u) * m.matrix) * b := by
      rw [← hmove]
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [hcore]; simp only [Matrix.mul_assoc]; rfl

private theorem right_factors (β : SimpleRoot n) (m : Monomial F n) (a b : Mat F n)
    (ha : Upper a) (hb : Upper b) :
    let v := b β.row β.col
    ∃ c, Upper (a * rightCorrection β m v) ∧ Upper c ∧
      (a * m.matrix * b) * (β.w (-1 : Fˣ)).matrix =
        (a * rightCorrection β m v) * (rightPivot β m v).matrix * c := by
  dsimp only
  let v := b β.row β.col
  let b₀ := transvection β.row β.col (-v) * b
  have hb₀ : Upper b₀ := upper_mul (upper_transvection (root_lt β) _) hb
  have hz : b₀ β.row β.col = 0 := by
    rw [show b₀ = transvection β.row β.col (-v) * b from rfl,
      simple_entry_mul β (upper_transvection (root_lt β) _) hb]
    simp [transvection, (root_lt β).ne, v]
  have hsplit : b = transvection β.row β.col v * b₀ := by
    simp [b₀, ← Matrix.mul_assoc, transvection_mul_transvection_same _ _ (root_lt β).ne]
  let W := β.w (-1 : Fˣ)
  have hmove := mul_pullback W b₀
  obtain ⟨c,hc,hcore⟩ := right_core β m v
  refine ⟨c * pullback W b₀, upper_mul ha (upper_rightCorrection β m v),
    upper_mul hc (simple_pullback_upper β _ hb₀ hz), ?_⟩
  change (a * m.matrix * b) * W.matrix = _
  calc
    _ = a * (m.matrix * transvection β.row β.col v) * (b₀ * W.matrix) := by
      rw [hsplit]
      simp only [Matrix.mul_assoc]
    _ = a * (m.matrix * transvection β.row β.col v * W.matrix) * pullback W b₀ := by
      rw [← hmove]
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [hcore]; simp only [Matrix.mul_assoc]; rfl

theorem reflectionUpdate : ReflectionUpdate := by
  intro F _ n g m α t
  constructor
  · rintro ⟨a,b,ha,hb,rfl,rfl⟩
    obtain ⟨c,hc,hb',eq⟩ := left_factors α m a b ha hb
    exact ⟨c,_,hc,hb',eq⟩
  · rintro ⟨a,b,ha,hb,rfl,rfl⟩
    obtain ⟨c,ha',hc,eq⟩ := right_factors α m a b ha hb
    exact ⟨_,c,ha',hc,eq⟩

open scoped Classical in
private theorem left_perm (α : SimpleRoot n) (m : Monomial F n) (u : F) (j : Fin n) :
    (leftPivot α m u).perm j =
      if u = 0 ∨ LeftPositive α m then α.swap (m.perm j) else m.perm j := by
  classical
  by_cases hu : u = 0 <;> by_cases hp : LeftPositive α m <;>
    simp [leftPivot, hu, hp, Monomial.mul, SimpleRoot.w, SimpleRoot.h, Monomial.diagonal]

open scoped Classical in
private theorem right_perm_inv (β : SimpleRoot n) (m : Monomial F n) (v : F) (i : Fin n) :
    (rightPivot β m v).perm.symm i =
      if v = 0 ∨ RightPositive β m then β.swap (m.perm.symm i) else m.perm.symm i := by
  classical
  by_cases hv : v = 0 <;> by_cases hp : RightPositive β m <;>
    simp [rightPivot, hv, hp, Monomial.mul, SimpleRoot.w, SimpleRoot.h, Monomial.diagonal, swap_symm]

private theorem transvection_at (α : SimpleRoot n) (i j : Fin n) (c : F) :
    transvection i j c α.row α.col = if i = α.row ∧ j = α.col then c else 0 := by
  simp [transvection, (root_lt α).ne, Matrix.single_apply]

theorem residualCoordinates : ResidualCoordinates := by
  classical
  intro F _ n m α β a b ha hb
  dsimp only
  let u := -a α.row α.col
  let v := b β.row β.col
  let gl := (α.w (1 : Fˣ)).matrix * (a * m.matrix * b)
  let gr := a * m.matrix * b * (β.w (-1 : Fˣ)).matrix
  let ml := leftPivot α m u
  let mr := rightPivot β m v
  let lc := leftCorrection α m u
  let rc := rightCorrection β m v
  let i := m.perm.symm α.row
  let j := m.perm.symm α.col
  have hi_def : m.perm.symm α.row = i := rfl
  have hj_def : m.perm.symm α.col = j := rfl
  let d : F := m.weight β.row
  let e : F := m.weight β.col
  have hd : d ≠ 0 := Units.ne_zero _
  have he : e ≠ 0 := Units.ne_zero _
  have hleft : RightCoordinate β gl ml (lc β.row β.col + v) := by
    obtain ⟨c,hc,hb',eq⟩ := left_factors α m a b ha hb
    exact ⟨c,lc*b,hc,hb',eq,(simple_entry_mul β (upper_leftCorrection α m u) hb).symm⟩
  have hright : LeftCoordinate α gr mr (u - rc α.row α.col) := by
    obtain ⟨c,ha',hc,eq⟩ := right_factors β m a b ha hb
    refine ⟨a*rc,c,ha',hc,eq,?_⟩
    rw [simple_entry_mul α ha (upper_rightCorrection β m v)]
    change u - rc α.row α.col = -(a α.row α.col + rc α.row α.col)
    simp only [u, sub_eq_add_neg, neg_add_rev, add_comm]
  refine ⟨?_, ?_, ?_⟩
  · intro hf hr
    have hfi : ¬ (i = β.row ∧ j = β.col) := by
      rintro ⟨hi,hj⟩
      exact hf ⟨(m.perm.symm_apply_eq.mp hi).symm,(m.perm.symm_apply_eq.mp hj).symm⟩
    have hri : ¬ (i = β.col ∧ j = β.row) := by
      rintro ⟨hi,hj⟩
      exact hr ⟨(m.perm.symm_apply_eq.mp hj).symm,(m.perm.symm_apply_eq.mp hi).symm⟩
    refine ⟨?_, ?_, fun _ => ?_, fun _ => ?_⟩
    · change RightPositive β ml ↔ RightPositive β m
      unfold RightPositive ml
      rw [left_perm, left_perm]
      split_ifs
      · exact swap_order α _ _ hf hr
      · rfl
    · change LeftPositive α mr ↔ LeftPositive α m
      unfold LeftPositive mr
      rw [right_perm_inv, right_perm_inv]
      split_ifs
      · exact swap_order β _ _ hfi hri
      · rfl
    · have hz : lc β.row β.col = 0 := by
        by_cases h : u = 0 <;> by_cases hp : LeftPositive α m <;>
          simp [lc, leftCorrection, h, hp, transvection_at, hi_def, hj_def, hfi, hri, and_comm,
            (root_lt β).ne]
      simpa only [hz, zero_add] using hleft
    · have hz : rc α.row α.col = 0 := by
        by_cases h : v = 0 <;> by_cases hp : RightPositive β m <;>
          simp [rc, rightCorrection, h, hp, transvection_at, hf, hr, and_comm, (root_lt α).ne]
      simpa only [hz, sub_zero] using hright
  · intro hf
    have hi : i = β.row := m.perm.symm_apply_eq.mpr hf.1.symm
    have hj : j = β.col := m.perm.symm_apply_eq.mpr hf.2.symm
    have hlp : LeftPositive α m := by
      simpa only [LeftPositive, hi_def, hj_def, hi, hj] using (root_lt β)
    have hrp : RightPositive β m := by simpa only [RightPositive, hf.1, hf.2] using (root_lt α)
    have hL : ¬ RightPositive β ml := by
      unfold RightPositive ml
      simp [left_perm, hlp, hf.1, hf.2, SimpleRoot.swap, not_lt_of_gt (root_lt α)]
    have hR : ¬ LeftPositive α mr := by
      unfold LeftPositive mr
      simpa [right_perm_inv, hrp, hi_def, hj_def,
        hi, hj, SimpleRoot.swap] using (not_lt_of_gt (root_lt β))
    refine ⟨hL,hR,?_,?_⟩
    · have hc : lc β.row β.col + v = v - u / (d/e) := by
        by_cases h : u = 0
        · simp [lc, leftCorrection, h, (root_lt β).ne]
        · simp only [lc, leftCorrection, h, hlp, ↓reduceIte, hi_def,
            hj_def, hi, hj, transvection_at, and_self, ↓reduceIte]
          change e * (-u) / d + v = _
          field_simp
          ring
      exact hc ▸ hleft
    · have hc : u - rc α.row α.col = -((d/e) * (v - u / (d/e))) := by
        by_cases h : v = 0
        · simp [rc, rightCorrection, h, (root_lt α).ne]
          field_simp
        · simp only [rc, rightCorrection, h, hrp, ↓reduceIte, hf.1, hf.2,
            transvection_at, and_self, ↓reduceIte]
          change u - d * v / e = _
          field_simp
          ring
      exact hc ▸ hright
  · intro hr
    have hi : i = β.col := m.perm.symm_apply_eq.mpr hr.2.symm
    have hj : j = β.row := m.perm.symm_apply_eq.mpr hr.1.symm
    have hlp : ¬ LeftPositive α m := by
      simpa only [LeftPositive, hi_def, hj_def, hi, hj] using (not_lt_of_gt (root_lt β))
    have hrp : ¬ RightPositive β m := by simpa only [RightPositive, hr.1, hr.2] using (not_lt_of_gt (root_lt α))
    refine ⟨?_,?_,?_,?_⟩
    · change RightPositive β ml ↔ u = 0
      unfold RightPositive ml
      by_cases h : u = 0 <;> simp [left_perm, h, hlp, hr.1, hr.2, SimpleRoot.swap,
        root_lt α, not_lt_of_gt (root_lt α)]
    · change LeftPositive α mr ↔ v = 0
      unfold LeftPositive mr
      by_cases h : v = 0 <;>
        simp [right_perm_inv, h, hrp, hi_def, hj_def,
          hi, hj, SimpleRoot.swap, root_lt β, not_lt_of_gt (root_lt β)]
    · intro h
      change u ≠ 0 at h
      have hc : lc β.row β.col + v = v - (e/d) / u := by
        simp only [lc, leftCorrection, h, hlp, ↓reduceIte, hi_def,
          hj_def, hi, hj, transvection_at, and_self, ↓reduceIte]
        change e * (-u⁻¹) / d + v = _
        field_simp
        ring
      exact hc ▸ hleft
    · intro h
      change v ≠ 0 at h
      have hc : u - rc α.row α.col = u - (e/d) / v := by
        simp only [rc, rightCorrection, h, hrp, ↓reduceIte, hr.1, hr.2,
          transvection_at, and_self, ↓reduceIte]
        change u - e * v⁻¹ / d = _
        field_simp
      exact hc ▸ hright

/-- The determinant of a monomial matrix in the column-permutation convention. -/
theorem monomial_det (m : Monomial F n) :
    m.matrix.det = (Equiv.Perm.sign m.perm : ℤ) * ∏ j, (m.weight j : F) := by
  let D := Matrix.diagonal fun j => (m.weight j : F)
  have eq : m.matrix = D.submatrix m.perm.symm id := by
    ext i j
    by_cases h : i = m.perm j
    · subst i
      simp [D, monomial_apply]
    · have h' : m.perm.symm i ≠ j := fun e => h (m.perm.symm_apply_eq.mp e)
      simp [D, monomial_apply, h, h']
  rw [eq, det_permute, det_diagonal]
  simp

private theorem two_entry_prod (α : SimpleRoot n) (s t : F) :
    (∏ j : Fin n, if j = α.row then s else if j = α.col then t else 1) = s * t := by
  classical
  rw [← Finset.prod_subset (Finset.subset_univ ({α.row, α.col} : Finset (Fin n))),
    Finset.prod_pair (root_lt α).ne]
  · simp [(root_lt α).ne.symm]
  · intro j _ hj
    have h₁ : j ≠ α.row := fun h => hj (by simp [h])
    have h₂ : j ≠ α.col := fun h => hj (by simp [h])
    simp [h₁,h₂]

theorem signedSwap_det (α : SimpleRoot n) (t : Fˣ) : (α.w t).matrix.det = 1 := by
  rw [monomial_det]
  change (Equiv.Perm.sign α.swap : ℤ) *
    (∏ j : Fin n, (↑(if j = α.row then -t⁻¹ else if j = α.col then t else 1) : F)) = 1
  simp only [SimpleRoot.swap, Equiv.Perm.sign_swap (root_lt α).ne, Units.val_neg,
    Units.val_one, Int.cast_neg, Int.cast_one, apply_ite (fun x : Fˣ => (x : F)),
    Units.val_inv_eq_inv_val, two_entry_prod]
  simp [Units.ne_zero t]

theorem rootDiagonal_det (α : SimpleRoot n) (t : Fˣ) : (α.h t).matrix.det = 1 := by
  unfold SimpleRoot.h
  rw [diagonal_matrix, det_diagonal]
  simp [apply_ite (fun x : Fˣ => (x : F)), two_entry_prod, Units.val_inv_eq_inv_val, Units.ne_zero t]

private theorem coe_SL_inv (g : Matrix.SpecialLinearGroup (Fin n) F) :
    ((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) F) : Mat F n) = (g : Mat F n)⁻¹ := by
  symm
  apply Matrix.inv_eq_left_inv
  rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]

/-- The upper unitriangular subgroup of the finite special linear group. -/
def upperSubgroup (F : Type*) [Field F] (n : ℕ) :
    Subgroup (Matrix.SpecialLinearGroup (Fin n) F) where
  carrier := {g | Upper (g : Mat F n)}
  one_mem' := upper_one
  mul_mem' := upper_mul
  inv_mem' {g} hg := by
    change Upper ((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) F) : Mat F n)
    rw [coe_SL_inv]
    exact upper_inv hg

private def monomialInv (m : Monomial F n) : Monomial F n :=
  ⟨m.perm.symm, fun j => (m.weight (m.perm.symm j))⁻¹⟩

private theorem monomial_inv_mul (m : Monomial F n) :
    (monomialInv m).matrix * m.matrix = 1 := by
  rw [← matrix_monomial_mul]
  ext i j
  by_cases h : i = j <;>
    simp [monomial_apply, Monomial.mul, monomialInv, Matrix.one_apply, h]

/-- The determinant-one monomial subgroup, realized as a subgroup of SL. -/
def monomialSubgroup (F : Type*) [Field F] (n : ℕ) :
    Subgroup (Matrix.SpecialLinearGroup (Fin n) F) where
  carrier := {g | ∃ m : Monomial F n, (g : Mat F n) = m.matrix}
  one_mem' := by
    refine ⟨Monomial.diagonal (fun _ => 1), ?_⟩
    rw [Matrix.SpecialLinearGroup.coe_one, diagonal_matrix]
    simp
  mul_mem' {g k} := by
    rintro ⟨m,hm⟩ ⟨l,hl⟩
    exact ⟨m.mul l, by rw [Matrix.SpecialLinearGroup.coe_mul, hm, hl, matrix_monomial_mul]⟩
  inv_mem' {g} := by
    rintro ⟨m,hm⟩
    refine ⟨monomialInv m, ?_⟩
    rw [coe_SL_inv, hm]
    exact Matrix.inv_eq_left_inv (monomial_inv_mul m)

/-- A cell is the double coset of the corresponding determinant-one monomial in SL. -/
theorem cell_iff_group_factorization
    (g : Matrix.SpecialLinearGroup (Fin n) F) (m : Monomial F n) (hm : m.matrix.det = 1) :
    Cell (g : Mat F n) m ↔
      ∃ a b : upperSubgroup F n,
        g = (a : Matrix.SpecialLinearGroup (Fin n) F) * ⟨m.matrix,hm⟩ * b := by
  constructor
  · rintro ⟨a,b,ha,hb,he⟩
    let A : upperSubgroup F n := ⟨⟨a,upper_det ha⟩,ha⟩
    let B : upperSubgroup F n := ⟨⟨b,upper_det hb⟩,hb⟩
    exact ⟨A,B,Matrix.SpecialLinearGroup.ext _ _ fun i j =>
      congrArg (fun x : Mat F n => x i j) he⟩
  · rintro ⟨a,b,he⟩
    exact ⟨_,_,a.prop,b.prop,congrArg (fun x : Matrix.SpecialLinearGroup (Fin n) F =>
      (x : Mat F n)) he⟩

/-- The monomial returned by `p` viewed in the monomial subgroup of SL. -/
def pInSubgroup (g : Matrix.SpecialLinearGroup (Fin n) F) : monomialSubgroup F n :=
  ⟨⟨(p g).val.matrix,(p g).prop⟩,⟨(p g).val,rfl⟩⟩

end KTheoryFoundations.Bruhat
