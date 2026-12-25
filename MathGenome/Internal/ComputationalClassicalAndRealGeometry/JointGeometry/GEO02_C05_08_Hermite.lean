import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_MatrixForms
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C05_08_Hermite
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Ring

namespace JointGeometry.Hermite

open Matrix
open Specs.JointGeometry.Hermite hiding rowHermite
open Specs.JointGeometry.MatrixForms (rowHermiteForm)

abbrev rowHermite : Algorithm := Specs.JointGeometry.Hermite.rowHermite

private def Inverse {m : ℕ} (T : Transform m) : Prop :=
  T.1 * T.2 = 1 ∧ T.2 * T.1 = 1

private theorem inverse_id (m : ℕ) : Inverse (identity m) := by
  simp [Inverse, identity]

private theorem inverse_comp {m : ℕ} {T S : Transform m}
    (hT : Inverse T) (hS : Inverse S) : Inverse (followedBy T S) := by
  rcases hT with ⟨ht, ht'⟩
  rcases hS with ⟨hs, hs'⟩
  constructor
  · change (S.1 * T.1) * (T.2 * S.2) = 1
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc T.1, ht, Matrix.one_mul, hs]
  · change (T.2 * S.2) * (S.1 * T.1) = 1
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc S.2, hs', Matrix.one_mul, ht']

private theorem comp_apply {m n : ℕ} (T S : Transform m)
    (A : Matrix (Fin m) (Fin n) ℤ) :
    (followedBy T S).1 * A = S.1 * (T.1 * A) :=
  Matrix.mul_assoc _ _ _

private theorem mixRows_mul {m n : ℕ} (k : Fin m) (a b c d : ℤ)
    (A : Matrix (Fin (m + 1)) (Fin n) ℤ) :
    mixRows k a b c d 1 * A = mixRows k a b c d A := by
  have entry (s t : ℤ) (j : Fin n) :
      (∑ l, (s * (1 : Square (m + 1)) 0 l + t * (1 : Square (m + 1)) k.succ l) * A l j)
        = s * A 0 j + t * A k.succ j := by
    simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    rw [← Matrix.mul_apply, ← Matrix.mul_apply, Matrix.one_mul]
  ext i j
  refine Fin.cases ?_ (fun l => ?_) i
  · simpa only [Matrix.mul_apply, mixRows, Fin.cases_zero] using entry a b j
  · by_cases h : l = k
    · simpa only [Matrix.mul_apply, mixRows, Fin.cases_succ, h, ite_true] using entry c d j
    · simp only [Matrix.mul_apply, mixRows, Fin.cases_succ, h, ite_false]
      rw [← Matrix.mul_apply, Matrix.one_mul]

private theorem mix_inverse_rows {m n : ℕ} (k : Fin m) (a b c d : ℤ)
    (h : a * d - b * c = 1) (A : Matrix (Fin (m + 1)) (Fin n) ℤ) :
    mixRows k a b c d (mixRows k d (-b) (-c) a A) = A := by
  ext i j
  refine Fin.cases ?_ (fun l => ?_) i
  · simp only [mixRows, Fin.cases_zero, Fin.cases_succ, ite_true]
    calc
      _ = (a * d - b * c) * A 0 j := by ring
      _ = _ := by rw [h, one_mul]
  · by_cases hl : l = k
    · subst l
      simp only [mixRows, Fin.cases_zero, Fin.cases_succ, ite_true]
      calc
        _ = (a * d - b * c) * A k.succ j := by ring
        _ = _ := by rw [h, one_mul]
    · simp [mixRows, hl]

private theorem inverse_mix {m : ℕ} (k : Fin m) (a b c d : ℤ)
    (h : a * d - b * c = 1) : Inverse (mix k a b c d) := by
  constructor
  · change mixRows k a b c d 1 * mixRows k d (-b) (-c) a 1 = 1
    rw [mixRows_mul, mix_inverse_rows k a b c d h]
  · change mixRows k d (-b) (-c) a 1 * mixRows k a b c d 1 = 1
    rw [mixRows_mul]
    have h' : d * a - (-b) * (-c) = 1 := by simpa [mul_comm d a] using h
    simpa only [neg_neg] using mix_inverse_rows k d (-b) (-c) a h' (1 : Square (m + 1))

private theorem zero_column_mul {m n : ℕ} (U : Square m)
    (A : Matrix (Fin m) (Fin n) ℤ) (j : Fin n) (h : ∀ i, A i j = 0) :
    ∀ i, (U * A) i j = 0 := by
  intro i
  simp [Matrix.mul_apply, h]

private theorem firstColumn_none {n : ℕ} {p : Fin n → Bool}
    (h : firstColumn p = none) : ∀ j, ¬ p j := by
  simpa [firstColumn] using h

private theorem firstColumn_some {n : ℕ} {p : Fin n → Bool} {j : Fin n}
    (h : firstColumn p = some j) : p j ∧ ∀ i < j, ¬ p i := by
  exact (List.find?_ofFn_eq_some_of_injective (f := id) Function.injective_id).mp h

private theorem firstColumn_eq {n : ℕ} {p : Fin n → Bool} {j : Fin n}
    (hj : p j) (h : ∀ i < j, ¬ p i) : firstColumn p = some j :=
  (List.find?_ofFn_eq_some_of_injective (f := id) Function.injective_id).mpr ⟨hj, h⟩

private theorem lift_mul_zero {m n : ℕ} (T : Square m)
    (A : Matrix (Fin (m + 1)) (Fin n) ℤ) (j : Fin n) :
    (liftSquare T * A) 0 j = A 0 j := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ, liftSquare]

private theorem lift_mul_succ {m n : ℕ} (T : Square m)
    (A : Matrix (Fin (m + 1)) (Fin n) ℤ) (i : Fin m) (j : Fin n) :
    (liftSquare T * A) i.succ j = (T * tailRows A) i j := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ, liftSquare, tailRows]

private theorem lift_one {m : ℕ} : liftSquare (1 : Square m) = 1 := by
  ext i j
  refine Fin.cases ?_ (fun k => ?_) i <;> refine Fin.cases ?_ (fun l => ?_) j <;>
    (simp [liftSquare, Matrix.one_apply]; try exact fun h => Fin.succ_ne_zero _ h.symm)

private theorem lift_mul {m : ℕ} (T S : Square m) :
    liftSquare T * liftSquare S = liftSquare (T * S) := by
  ext i j
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [lift_mul_zero, liftSquare]
  · refine Fin.cases ?_ (fun l => ?_) j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_succ, liftSquare]

private theorem inverse_lift {m : ℕ} {T : Transform m}
    (h : Inverse T) : Inverse (liftTransform T) := by
  rcases h with ⟨h₁, h₂⟩
  exact ⟨by simp [liftTransform, lift_mul, h₁, lift_one],
    by simp [liftTransform, lift_mul, h₂, lift_one]⟩

private theorem inverse_positive {m n : ℕ} (A : Matrix (Fin (m + 1)) (Fin n) ℤ)
    (j : Fin n) : Inverse (positiveFirst A j) := by
  suffices h : (positiveFirst A j).1 * (positiveFirst A j).2 = 1 from ⟨h, h⟩
  unfold positiveFirst
  dsimp only
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  refine Fin.cases ?_ (fun k => ?_) i
  · simp only [Fin.cases_zero]
    split <;> decide
  · simp

private theorem positive_apply_zero {m n : ℕ} (A : Matrix (Fin (m + 1)) (Fin n) ℤ)
    (j : Fin n) : 0 ≤ ((positiveFirst A j).1 * A) 0 j := by
  simp only [positiveFirst, Matrix.diagonal_mul, Fin.cases_zero]
  split <;> simp <;> omega

private theorem clearStep_spec {m n : ℕ} (A : Matrix (Fin (m + 1)) (Fin n) ℤ)
    (j : Fin n) (k : Fin m) :
    let T := clearStep A j k
    Inverse T ∧ 0 ≤ (T.1 * A) 0 j ∧ (T.1 * A) k.succ j = 0 ∧
      ∀ l : Fin m, l ≠ k → (T.1 * A) l.succ j = A l.succ j := by
  dsimp only
  let x := A 0 j
  let y := A k.succ j
  let g : ℤ := Int.gcd x y
  let a := Int.gcdA x y
  let b := Int.gcdB x y
  by_cases hg : g = 0
  · have hz : x = 0 ∧ y = 0 := Int.gcd_eq_zero_iff.mp (Int.ofNat_eq_zero.mp hg)
    have hT : clearStep A j k = identity _ := ite_eq_left hg
    rw [hT]
    simp only [identity, Matrix.one_mul]
    exact ⟨inverse_id _, by rw [show A 0 j = x from rfl, hz.1],
      hz.2, fun _ _ => trivial⟩
  · have hx : x / g * g = x := Int.ediv_mul_cancel (Int.gcd_dvd_left x y)
    have hy : y / g * g = y := Int.ediv_mul_cancel (Int.gcd_dvd_right x y)
    have hb : x * a + y * b = g := (Int.gcd_eq_gcd_ab x y).symm
    have hd : a * (x / g) - b * (-(y / g)) = 1 := by
      apply mul_right_cancel₀ hg
      calc
        _ = (x / g * g) * a + (y / g * g) * b := by ring
        _ = _ := by rw [hx, hy, hb, one_mul]
    have hc : -(y / g) * x + (x / g) * y = 0 := by
      calc
        _ = -(y / g) * (x / g * g) + (x / g) * (y / g * g) := by rw [hx, hy]
        _ = 0 := by ring
    have hT : clearStep A j k = mix k a b (-(y / g)) (x / g) := ite_eq_right hg
    rw [hT]
    simp only [mix, mixRows_mul]
    refine ⟨inverse_mix k a b (-(y / g)) (x / g) hd, ?_, ?_, ?_⟩
    · simp only [mixRows, Fin.cases_zero]
      change 0 ≤ a * x + b * y
      rw [mul_comm a, mul_comm b, hb]
      exact Int.natCast_nonneg _
    · simpa only [mixRows, Fin.cases_succ, ite_true] using hc
    · intro l hl
      simp [mixRows, hl]

private theorem clearColumn_spec {m n : ℕ} (j : Fin n) (ks : List (Fin m))
    (A : Matrix (Fin (m + 1)) (Fin n) ℤ) (h₀ : 0 ≤ A 0 j) :
    let T := clearColumn j ks A
    Inverse T ∧ 0 ≤ (T.1 * A) 0 j ∧
      ∀ l : Fin m, (l ∈ ks ∨ A l.succ j = 0) → (T.1 * A) l.succ j = 0 := by
  induction ks generalizing A with
  | nil => simpa [clearColumn, identity, inverse_id] using
      (show Inverse (identity (m + 1)) ∧ 0 ≤ A 0 j ∧
          (∀ l : Fin m, A l.succ j = 0 → A l.succ j = 0) from
        ⟨inverse_id _, h₀, fun _ h => h⟩)
  | cons k ks ih =>
    rcases clearStep_spec A j k with ⟨hInv, hp, hk, hOther⟩
    rcases ih ((clearStep A j k).1 * A) hp with ⟨hInv', hp', hRows⟩
    dsimp only [clearColumn]
    rw [comp_apply]
    refine ⟨inverse_comp hInv hInv', hp', ?_⟩
    intro l hl
    apply hRows
    by_cases he : l = k
    · exact Or.inr (he ▸ hk)
    · rcases hl with h | h
      · exact Or.inl ((List.mem_cons.mp h).resolve_left he)
      · exact Or.inr ((hOther l he).trans h)

private theorem reduceStep_spec {m n : ℕ} (A : Matrix (Fin (m + 1)) (Fin n) ℤ)
    (k : Fin m) :
    let T := reduceStep A k
    Inverse T ∧ (∀ (l : Fin m) j, (T.1 * A) l.succ j = A l.succ j) ∧
      ∀ j, A k.succ j = 0 → (T.1 * A) 0 j = A 0 j := by
  dsimp only [reduceStep]
  split
  · exact ⟨inverse_id _, by simp [identity], by simp [identity]⟩
  · rename_i j _
    let q := -(A 0 j / A k.succ j)
    refine ⟨inverse_mix k 1 q 0 1 (by simp), ?_, ?_⟩
    · intro l c
      simp only [mix, mixRows_mul, mixRows, Fin.cases_succ, zero_mul, one_mul, zero_add]
      split
      · rename_i h
        subst l
        rfl
      · rfl
    · intro c hc
      simp [mix, mixRows_mul, mixRows, hc]

private theorem reduceStep_at {m n : ℕ} (A : Matrix (Fin (m + 1)) (Fin n) ℤ)
    (k : Fin m) (j : Fin n) (hp : 0 < A k.succ j) (hz : ∀ c < j, A k.succ c = 0) :
    0 ≤ ((reduceStep A k).1 * A) 0 j ∧
      ((reduceStep A k).1 * A) 0 j < A k.succ j := by
  have h : firstColumn (fun j => decide (A k.succ j ≠ 0)) = some j := by
    apply firstColumn_eq
    · simp [ne_of_gt hp]
    · simpa using hz
  unfold reduceStep
  rw [h]
  simp only [mix, mixRows_mul, mixRows, Fin.cases_zero, one_mul]
  have hh : A 0 j + -(A 0 j / A k.succ j) * A k.succ j = A 0 j % A k.succ j := by
    rw [Int.emod_def]
    ring
  rw [hh]
  exact ⟨Int.emod_nonneg _ (ne_of_gt hp), Int.emod_lt_of_pos _ hp⟩

private theorem reduceFirst_spec {m n : ℕ} (ks : List (Fin m))
    (A : Matrix (Fin (m + 1)) (Fin n) ℤ) :
    let T := reduceFirst ks A
    Inverse T ∧ (∀ (l : Fin m) j, (T.1 * A) l.succ j = A l.succ j) ∧
      ∀ j, (∀ l ∈ ks, A l.succ j = 0) → (T.1 * A) 0 j = A 0 j := by
  induction ks generalizing A with
  | nil => exact ⟨inverse_id _, by simp [reduceFirst, identity], by simp [reduceFirst, identity]⟩
  | cons k ks ih =>
    rcases reduceStep_spec A k with ⟨hInv, hTail, hTop⟩
    rcases ih ((reduceStep A k).1 * A) with ⟨hInv', hTail', hTop'⟩
    dsimp only [reduceFirst]
    rw [comp_apply]
    refine ⟨inverse_comp hInv hInv', fun l j => (hTail' l j).trans (hTail l j), ?_⟩
    intro j hj
    rw [hTop', hTop j (hj k (by simp))]
    intro l hl
    exact (hTail l j).trans (hj l (List.mem_cons_of_mem _ hl))

private theorem reduceFirst_at {m n : ℕ} (ks : List (Fin m))
    (A : Matrix (Fin (m + 1)) (Fin n) ℤ) (k : Fin m) (j : Fin n)
    (hs : ks.Pairwise (· < ·)) (hk : k ∈ ks)
    (hp : 0 < A k.succ j) (hz : ∀ c < j, A k.succ c = 0)
    (hl : ∀ l > k, A l.succ j = 0) :
    0 ≤ ((reduceFirst ks A).1 * A) 0 j ∧
      ((reduceFirst ks A).1 * A) 0 j < A k.succ j := by
  induction ks generalizing A with
  | nil => simp at hk
  | cons b bs ih =>
    obtain ⟨hsb, hss⟩ := List.pairwise_cons.mp hs
    rcases reduceStep_spec A b with ⟨_, hTail, _⟩
    dsimp only [reduceFirst]
    rw [comp_apply]
    rcases List.mem_cons.mp hk with h | h
    · subst b
      rw [(reduceFirst_spec bs ((reduceStep A k).1 * A)).2.2 j
        (fun l hm => (hTail l j).trans (hl l (hsb l hm)))]
      exact reduceStep_at A k j hp hz
    · have hh := ih ((reduceStep A b).1 * A) hss h
        (by rwa [hTail]) (fun c hc => (hTail k c).trans (hz c hc))
        (fun l hlt => (hTail l j).trans (hl l hlt))
      simpa only [hTail] using hh

private theorem zero_form {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (h : ∀ i j, A i j = 0) : rowHermiteForm A := by
  refine ⟨0, fun i => Fin.elim0 i, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact Fin.elim0 i
  · intro i
    exact Fin.elim0 i
  · intro i
    exact Fin.elim0 i
  · exact fun i j _ => h i j
  · intro i
    exact Fin.elim0 i
  · intro i
    exact Fin.elim0 i

private theorem prepend_pivot {m n : ℕ} (A : Matrix (Fin (m + 1)) (Fin n) ℤ)
    (j : Fin n) (r : Fin (m + 1)) (p : Fin r.val → Fin n)
    (hTop : 0 < A 0 j) (hLeft : ∀ c < j, A 0 c = 0)
    (hZero : ∀ (l : Fin m) c, c ≤ j → A l.succ c = 0)
    (hPivots : ∀ i l, i < l → p i < p l)
    (hPos : ∀ i, 0 < A (Fin.castLE (Nat.le_of_lt_succ r.isLt) i).succ (p i))
    (hLead : ∀ i c, c < p i → A (Fin.castLE (Nat.le_of_lt_succ r.isLt) i).succ c = 0)
    (hLast : ∀ (l : Fin m) c, r.val ≤ l.val → A l.succ c = 0)
    (hLower : ∀ i (l : Fin m), Fin.castLE (Nat.le_of_lt_succ r.isLt) i < l →
      A l.succ (p i) = 0)
    (hUpper : ∀ i (l : Fin m), l < Fin.castLE (Nat.le_of_lt_succ r.isLt) i →
      0 ≤ A l.succ (p i) ∧ A l.succ (p i) < A (Fin.castLE (Nat.le_of_lt_succ r.isLt) i).succ (p i))
    (hReduce : ∀ i, 0 ≤ A 0 (p i) ∧ A 0 (p i) < A (Fin.castLE (Nat.le_of_lt_succ r.isLt) i).succ (p i)) :
    rowHermiteForm A := by
  let row : Fin r.val → Fin m := Fin.castLE (Nat.le_of_lt_succ r.isLt)
  let row' : Fin (r.val + 1) → Fin (m + 1) := Fin.castLE (Nat.le_of_lt_succ r.succ.isLt)
  have hr0 : row' 0 = 0 := rfl
  have hrs (i : Fin r.val) : row' i.succ = (row i).succ := rfl
  have hj (i : Fin r.val) : j < p i := by
    by_contra! h
    have hz := hZero (row i) (p i) h
    exact (ne_of_gt (hPos i)) hz
  refine ⟨r.succ, Fin.cons (α := fun _ => Fin n) j p, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i l h
    revert h
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun l => ?_) l
    · simp
    · exact fun _ => hj l
    · simp
    · exact fun h => hPivots i l (Fin.succ_lt_succ_iff.mp h)
  · intro i
    change 0 < A (row' i) (Fin.cons (α := fun _ => Fin n) j p i)
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa only [hr0, Fin.cons_zero] using hTop
    · simpa only [hrs, Fin.cons_succ] using hPos i
  · intro i c hc
    change A (row' i) c = 0
    revert hc
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa only [hr0, Fin.cons_zero] using hLeft c
    · simpa only [hrs, Fin.cons_succ] using hLead i c
  · intro l c
    refine Fin.cases ?_ (fun l => ?_) l
    · simp
    · intro h
      exact hLast l c (by simpa using h)
  · intro i l
    change row' i < l → A l (Fin.cons (α := fun _ => Fin n) j p i) = 0
    refine Fin.cases ?_ (fun i => ?_) i
    · refine Fin.cases ?_ (fun l => ?_) l
      · simp [hr0]
      · exact fun _ => hZero l j le_rfl
    · refine Fin.cases ?_ (fun l => ?_) l
      · simp
      · simpa only [hrs, Fin.cons_succ, Fin.succ_lt_succ_iff] using hLower i l
  · intro i l
    change l < row' i → 0 ≤ A l (Fin.cons (α := fun _ => Fin n) j p i) ∧
      A l (Fin.cons (α := fun _ => Fin n) j p i) < A (row' i) (Fin.cons (α := fun _ => Fin n) j p i)
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [hr0]
    · refine Fin.cases ?_ (fun l => ?_) l
      · simpa [hrs] using hReduce i
      · simpa only [hrs, Fin.cons_succ, Fin.succ_lt_succ_iff] using hUpper i l

private theorem reduce_form {m n : ℕ} (A : Matrix (Fin (m + 1)) (Fin n) ℤ) (j : Fin n)
    (hTop : 0 < A 0 j) (hLeft : ∀ c < j, A 0 c = 0)
    (hZero : ∀ (l : Fin m) c, c ≤ j → A l.succ c = 0)
    (hTail : rowHermiteForm (tailRows A)) :
    rowHermiteForm ((reduceFirst (List.ofFn id) A).1 * A) := by
  let ks : List (Fin m) := List.ofFn id
  let H := (reduceFirst ks A).1 * A
  rcases reduceFirst_spec ks A with ⟨_, hLowerRows, hTopRow⟩
  have hKeep (c : Fin n) (hc : c ≤ j) : H 0 c = A 0 c :=
    hTopRow c (fun l _ => hZero l c hc)
  obtain ⟨r, p, hPivots, hPos, hLead, hLast, hLower, hUpper⟩ := hTail
  refine prepend_pivot H j r p ?_ ?_ ?_ hPivots ?_ ?_ ?_ ?_ ?_ ?_
  · rwa [hKeep j le_rfl]
  · intro c hc
    rw [hKeep c hc.le, hLeft c hc]
  · intro l c hc
    exact (hLowerRows l c).trans (hZero l c hc)
  · simpa only [H, hLowerRows, tailRows] using hPos
  · simpa only [H, hLowerRows, tailRows] using hLead
  · simpa only [H, hLowerRows, tailRows] using hLast
  · simpa only [H, hLowerRows, tailRows] using hLower
  · simpa only [H, hLowerRows, tailRows] using hUpper
  · intro i
    let k : Fin m := Fin.castLE (Nat.le_of_lt_succ r.isLt) i
    have hs : ks.Pairwise (· < ·) := by
      apply List.pairwise_ofFn.mpr
      exact fun {i l} h => h
    have hk : k ∈ ks := List.mem_ofFn.mpr ⟨k, rfl⟩
    simpa only [H, hLowerRows] using
      reduceFirst_at ks A k (p i) hs hk (hPos i) (hLead i) (hLower i)

private theorem hermiteTransform_spec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    let T := hermiteTransform m A
    Inverse T ∧ rowHermiteForm (T.1 * A) := by
  induction m with
  | zero =>
    refine ⟨inverse_id _, zero_form _ ?_⟩
    exact fun i => Fin.elim0 i
  | succ m ih =>
    let p : Fin n → Bool := fun j => decide (∃ i, A i j ≠ 0)
    change Inverse (hermiteTransform (m + 1) A) ∧
      rowHermiteForm ((hermiteTransform (m + 1) A).1 * A)
    cases hp : firstColumn p with
    | none =>
      have hz (i : Fin (m + 1)) (j : Fin n) : A i j = 0 := by
        have h : ¬ ∃ l, A l j ≠ 0 := by simpa [p] using firstColumn_none hp j
        by_contra hne
        exact h ⟨i, hne⟩
      rw [hermiteTransform, show firstColumn (fun j => decide (∃ i, A i j ≠ 0)) = none from hp]
      exact ⟨inverse_id _, by simpa [identity] using zero_form A hz⟩
    | some j =>
      obtain ⟨hn, hz⟩ := firstColumn_some hp
      have hNonzero : ∃ i, A i j ≠ 0 := by simpa [p] using hn
      have hEarly (c : Fin n) (hc : c < j) (i : Fin (m + 1)) : A i c = 0 := by
        have h : ¬ ∃ l, A l c ≠ 0 := by simpa [p] using hz c hc
        by_contra hne
        exact h ⟨i, hne⟩
      let S := positiveFirst A j
      let ks : List (Fin m) := List.ofFn id
      let T := followedBy S (clearColumn j ks (S.1 * A))
      let B := T.1 * A
      rcases clearColumn_spec j ks (S.1 * A) (positive_apply_zero A j) with
        ⟨hI, hPos, hRows⟩
      have hT : Inverse T := inverse_comp (inverse_positive A j) hI
      have hClear (l : Fin m) : B l.succ j = 0 := by
        rw [show B = _ from comp_apply S (clearColumn j ks (S.1 * A)) A]
        exact hRows l (Or.inl (List.mem_ofFn.mpr ⟨l, rfl⟩))
      have hBpos : 0 < B 0 j := by
        have hBnonneg : 0 ≤ B 0 j := by
          rw [show B = _ from comp_apply S (clearColumn j ks (S.1 * A)) A]
          exact hPos
        by_contra! h
        have hAll : ∀ i, B i j = 0 :=
          Fin.cases (le_antisymm h hBnonneg) hClear
        have hBack : T.2 * B = A := by
          change T.2 * (T.1 * A) = A
          rw [← Matrix.mul_assoc, hT.2, Matrix.one_mul]
        obtain ⟨i, hi⟩ := hNonzero
        exact hi (hBack ▸ zero_column_mul T.2 B j hAll i)
      let L := hermiteTransform m (tailRows B)
      let R := liftTransform L
      let W := followedBy T R
      let C := W.1 * A
      have hC : C = R.1 * B := comp_apply T R A
      rcases ih (tailRows B) with ⟨hL, hTail⟩
      have hCtail (l : Fin m) (c : Fin n) : C l.succ c = (L.1 * tailRows B) l c := by
        rw [hC]
        exact lift_mul_succ L.1 B l c
      have hCtop : 0 < C 0 j := by
        rw [hC, show R.1 = liftSquare L.1 from rfl, lift_mul_zero]
        exact hBpos
      have hCearly (c : Fin n) (hc : c < j) : ∀ i, C i c = 0 :=
        zero_column_mul W.1 A c (hEarly c hc)
      have hCclear (l : Fin m) (c : Fin n) (hc : c ≤ j) : C l.succ c = 0 := by
        rcases lt_or_eq_of_le hc with hl | rfl
        · exact hCearly c hl _
        · rw [hCtail]
          exact zero_column_mul L.1 (tailRows B) c hClear l
      have hTailEq : tailRows C = L.1 * tailRows B := by
        ext l c
        exact hCtail l c
      have hCTail : rowHermiteForm (tailRows C) := hTailEq.symm ▸ hTail
      have hOut : hermiteTransform (m + 1) A = followedBy W (reduceFirst ks C) := by
        rw [hermiteTransform, show firstColumn (fun j => decide (∃ i, A i j ≠ 0)) = some j from hp]
      rw [hOut, comp_apply]
      exact ⟨inverse_comp (inverse_comp hT (inverse_lift hL)) (reduceFirst_spec ks C).1,
        reduce_form C j hCtop (fun c hc => hCearly c hc 0) hCclear hCTail⟩

/-- The computed form is Hermite and the returned transformations are mutual
integer inverses. -/
theorem rowHermite_correct : Specs.JointGeometry.Hermite.rowHermiteCorrect := by
  intro m n A
  obtain ⟨hInv, hForm⟩ := hermiteTransform_spec A
  exact ⟨hForm, rfl, hInv.1, hInv.2⟩

end JointGeometry.Hermite
