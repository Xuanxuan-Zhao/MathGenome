import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_D03_Weighted
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace JointGeometry.WeightedPSD

open Specs.JointGeometry.WeightedPSD

universe u v

def eliminate : EliminateType.{u} := @elimination

def checkRat : CheckRatType := @rationalTest

variable {K : Type u} [Field K] {n : ℕ}
variable {A : Matrix (Fin (n + 1)) (Fin (n + 1)) K}

private def rowValue (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (x : Fin n → K) : K :=
  ∑ j, A 0 j.succ * x j

private theorem quadratic_cons (hA : A.IsSymm) (t : K) (x : Fin n → K) :
    quadratic A (Fin.cons t x) =
      A 0 0 * t ^ 2 + 2 * t * rowValue A x + quadratic (trailing A) x := by
  have hs (i : Fin n) : A i.succ 0 = A 0 i.succ := hA.apply 0 i.succ
  have hrow : (∑ j : Fin n, t * A 0 j.succ * x j) = t * rowValue A x := by
    rw [rowValue, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ ↦ mul_assoc t _ _)
  have hcol : (∑ i : Fin n, x i * A i.succ 0 * t) = t * rowValue A x := by
    rw [rowValue, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hs]
    ring
  unfold quadratic
  simp_rw [Fin.sum_univ_succ (n := n), Fin.cons_zero, Fin.cons_succ]
  rw [Finset.sum_add_distrib, hrow, hcol]
  change t * A 0 0 * t + t * rowValue A x +
    (t * rowValue A x + ∑ i, ∑ j, x i * (trailing A) i j * x j) = _
  ring

private theorem shift_eq (x : Fin n → K) : shift A x = rowValue A x / A 0 0 := by
  simp only [shift, rowValue, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem quadratic_schur (hA : A.IsSymm) (x : Fin n → K) :
    quadratic (schur A) x = quadratic (trailing A) x - rowValue A x ^ 2 / A 0 0 := by
  have hs (i : Fin n) : A i.succ 0 = A 0 i.succ := hA.apply 0 i.succ
  unfold quadratic schur
  simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib]
  congr 1
  rw [rowValue, pow_two, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [hs]
  ring

private theorem complete_square (hA : A.IsSymm) (ha : A 0 0 ≠ 0)
    (t : K) (x : Fin n → K) :
    quadratic A (Fin.cons (t - shift A x) x) =
      A 0 0 * t ^ 2 + quadratic (schur A) x := by
  rw [quadratic_cons hA, shift_eq, quadratic_schur hA]
  field_simp
  ring

/-- In the new coordinates the pivot contributes a single square. -/
theorem completion : Completion.{u} := by
  intro K _ n A hA ha t x
  exact complete_square hA ha t x

theorem negativePivot : NegativePivot.{u} := by
  intro K _ _ _ n A ha h
  have htest := h (Fin.cons (1 : K) (0 : Fin n → K))
  unfold quadratic at htest
  simp_rw [Fin.sum_univ_succ (n := n), Fin.cons_zero, Fin.cons_succ] at htest
  simp at htest
  exact (not_lt_of_ge htest) ha

variable [LinearOrder K] [IsStrictOrderedRing K]

theorem zeroPivot : ZeroPivot.{u} := by
  intro K _ _ _ n A hA ha
  constructor
  · intro h
    have hrow (x : Fin n → K) : rowValue A x = 0 := by
      by_contra hne
      let t := -(quadratic (trailing A) x + 1) / (2 * rowValue A x)
      have ht : 2 * t * rowValue A x + quadratic (trailing A) x = -1 := by
        dsimp [t]
        field_simp
        ring
      have htest := h (Fin.cons t x)
      rw [quadratic_cons hA, ha, zero_mul, zero_add, ht] at htest
      exact (not_lt_of_ge htest) (neg_lt_zero.mpr zero_lt_one)
    constructor
    · intro j
      refine Fin.cases ha (fun i ↦ ?_) j
      simpa [rowValue, Pi.single_apply] using hrow (Pi.single i 1)
    · intro x
      have htest := h (Fin.cons 0 x)
      simpa [quadratic_cons hA] using htest
  · rintro ⟨hrow, ht⟩ y
    have hz (x : Fin n → K) : rowValue A x = 0 := by
      simp [rowValue, hrow]
    rw [← Fin.cons_self_tail y, quadratic_cons hA, ha, hz]
    simpa using ht (Fin.tail y)

theorem positivePivot : PositivePivot.{u} := by
  intro K _ _ _ n A hA ha
  constructor
  · intro h x
    have ht := h (pivotCoordinates A (0, x))
    rw [completion hA ha.ne' 0 x] at ht
    simpa using ht
  · intro h y
    obtain ⟨⟨t, x⟩, rfl⟩ := (pivotCoordinates A).surjective y
    rw [completion hA ha.ne']
    exact add_nonneg (mul_nonneg ha.le (sq_nonneg _)) (h x)

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
private theorem trailing_symmetric (h : A.IsSymm) : (trailing A).IsSymm :=
  h.submatrix Fin.succ

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem schur_symmetric (h : A.IsSymm) : (schur A).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  simp only [schur, h.apply i.succ j.succ, h.apply 0 j.succ, h.apply 0 i.succ]
  rw [mul_comm (A 0 j.succ) (A 0 i.succ)]

omit [IsStrictOrderedRing K] in
private theorem Certificate.Valid.prepend
    {B : Matrix (Fin n) (Fin n) K} {c : Certificate K n} (hc : Certificate.Valid c B)
    {w : K} (hw : 0 ≤ w) {v : Fin (n + 1) → K}
    (h : ∀ (t : K) (x : Fin n → K),
      quadratic A (Fin.cons t x) =
        w * (v 0 * t + ∑ j, v j.succ * x j) ^ 2 + quadratic B x) :
    Certificate.Valid (prepend w v c) A := by
  refine ⟨?_, ?_⟩
  · intro k
    refine Fin.cases ?_ (fun i ↦ ?_) k
    · simpa [WeightedPSD.prepend] using hw
    · simpa [WeightedPSD.prepend] using hc.1 i
  · intro y
    rw [← Fin.cons_self_tail y, h, hc.2]
    simp only [WeightedPSD.prepend, Fin.sum_univ_succ (n := n), Fin.cons_zero, Fin.cons_succ,
      zero_mul, zero_add]

theorem certificateCorrect : CertificateCorrect.{u} := by
  intro K _ _ _ n
  induction n with
  | zero =>
    intro A hA c hc
    simp only [elimination, Option.some.injEq] at hc
    subst c
    exact ⟨fun k ↦ k.elim0, fun x ↦ by simp [quadratic]⟩
  | succ n ih =>
    intro A hA c hc
    simp only [elimination] at hc
    split at hc
    · contradiction
    next hn =>
      split at hc
      next hz =>
        split at hc
        next hr =>
          cases he : elimination n (trailing A) with
          | none => simp [he] at hc
          | some d =>
            simp only [he, Option.map_some, Option.some.injEq] at hc
            subst c
            apply (ih (trailing_symmetric hA) d he).prepend (le_refl 0)
            intro t x
            have hrow : rowValue A x = 0 := by simp [rowValue, hr]
            simp [quadratic_cons hA, hz, hrow]
        · contradiction
      next hz =>
        have hp : 0 < A 0 0 := lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm hz)
        cases he : elimination n (schur A) with
        | none => simp [he] at hc
        | some d =>
          simp only [he, Option.map_some, Option.some.injEq] at hc
          subst c
          apply (ih (schur_symmetric hA) d he).prepend hp.le
          intro t x
          simpa [shift] using complete_square hA hz (t + shift A x) x

theorem Certificate.Valid.nonnegative
    {ι : Type v} [Fintype ι] {B : Matrix ι ι K}
    {c : (Fin n → K) × Matrix (Fin n) ι K} (h : Certificate.Valid c B) :
    Nonnegative B := by
  intro x
  rw [h.2]
  exact Finset.sum_nonneg (fun k _ ↦ mul_nonneg (h.1 k) (sq_nonneg _))

private theorem elimination_complete {n : ℕ} {B : Matrix (Fin n) (Fin n) K}
    (hs : B.IsSymm) (h : Nonnegative B) : (elimination n B).isSome = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [elimination]
    have hn : ¬ B 0 0 < 0 := fun hn ↦ negativePivot hn h
    rw [ite_eq_right hn]
    by_cases hz : B 0 0 = 0
    · obtain ⟨hr, ht⟩ := (zeroPivot hs hz).mp h
      rw [ite_eq_left hz, ite_eq_left (fun j : Fin n ↦ hr j.succ)]
      simpa using ih (trailing_symmetric hs) ht
    · rw [ite_eq_right hz]
      have hp : 0 < B 0 0 := lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm hz)
      simpa using ih (schur_symmetric hs) ((positivePivot hs hp).mp h)

theorem exactTest : ExactTest.{u} := by
  intro K _ _ _ n A hA
  refine ⟨fun ht ↦ ?_, elimination_complete hA⟩
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp ht
  exact (certificateCorrect hA c hc).nonnegative

theorem finiteDecomposition : FiniteDecomposition.{v, u} := by
  intro ι _ K _ _ _ A hA
  refine ⟨fun h ↦ ?_, fun ⟨c, hc⟩ ↦ hc.nonnegative⟩
  let e := (Fintype.equivFin ι).symm
  let B := A.submatrix e e
  have hs : B.IsSymm := hA.submatrix e
  have hreindex (x : ι → K) : quadratic B (x ∘ e) = quadratic A x := by
    simp only [quadratic, B, Matrix.submatrix_apply, Function.comp_apply]
    calc
      _ = ∑ i, ∑ j : ι, x (e i) * A (e i) j * x j := by
        apply Finset.sum_congr rfl
        intro i _
        exact e.sum_comp (fun j ↦ x (e i) * A (e i) j * x j)
      _ = _ := e.sum_comp (fun i ↦ ∑ j, x i * A i j * x j)
  have hB : Nonnegative B := by
    intro y
    have hy : (y ∘ e.symm) ∘ e = y := by
      funext i
      simp
    rw [← hy, hreindex]
    exact h _
  have ht := (exactTest hs).mpr hB
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp ht
  have hv := certificateCorrect hs c hc
  refine ⟨(c.1, fun k i ↦ c.2 k (e.symm i)), hv.1, fun x ↦ ?_⟩
  rw [← hreindex, hv.2]
  apply Finset.sum_congr rfl
  intro k _
  congr 2
  simpa using e.sum_comp (fun i ↦ c.2 k (e.symm i) * x i)

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem cast_prepend (w : ℚ) (v : Fin (n + 1) → ℚ) (c : Certificate ℚ n) :
    (prepend w v c).ratCast K = prepend (w : K) (fun i ↦ (v i : K)) (c.ratCast K) := by
  apply Prod.ext
  · funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [Certificate.ratCast, prepend]
  · apply Matrix.ext
    intro i j
    change ((Fin.cons (α := fun _ ↦ Fin (n + 1) → ℚ) v
      (fun k ↦ Fin.cons 0 (c.2 k)) i j : ℚ) : K) =
      Fin.cons (α := fun _ ↦ Fin (n + 1) → K) (fun l ↦ (v l : K))
        (fun k ↦ Fin.cons 0 (fun l ↦ (c.2 k l : K))) i j
    refine Fin.cases ?_ (fun k ↦ ?_) i
    · simp
    · refine Fin.cases ?_ (fun l ↦ ?_) j <;> simp

private theorem elimination_ratCast (n : ℕ) (A : Matrix (Fin n) (Fin n) ℚ) :
    elimination n (A.map (fun r : ℚ ↦ (r : K))) =
      (elimination n A).map (Certificate.ratCast K) := by
  induction n with
  | zero =>
    simp only [elimination, Option.map_some, Option.some.injEq]
    exact Prod.ext (funext fun i ↦ i.elim0) (funext fun i ↦ i.elim0)
  | succ n ih =>
    have ht : trailing (A.map (fun r : ℚ ↦ (r : K))) =
        (trailing A).map (fun r : ℚ ↦ (r : K)) := rfl
    have hs : schur (A.map (fun r : ℚ ↦ (r : K))) =
        (schur A).map (fun r : ℚ ↦ (r : K)) := by
      ext i j
      simp [schur]
    have hn : ((A 0 0 : ℚ) : K) < 0 ↔ A 0 0 < 0 := Rat.cast_lt_zero
    simp only [elimination, Matrix.map_apply, hn, Rat.cast_eq_zero, ht, hs, ih]
    split
    · rfl
    split
    · split
      · simp only [Option.map_map]
        congr 1
        funext c
        simpa [Function.comp_apply, Pi.zero_def] using (cast_prepend (K := K) 0 0 c).symm
      · rfl
    · simp only [Option.map_map]
      congr 1
      funext c
      simp only [Function.comp_apply]
      rw [cast_prepend]
      congr 1
      funext i
      refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp

theorem exactRational : ExactRational.{u} := by
  intro K _ _ _ n A hA
  rw [← exactTest (hA.map (fun r : ℚ ↦ (r : K)))]
  simp [rationalTest, elimination_ratCast]

/-- The rational output represents the quadratic form over every ordered field. -/
theorem rationalCertificate : RationalCertificate.{u} := by
  intro K _ _ _ n A c hA hc
  apply certificateCorrect (hA.map (fun r : ℚ ↦ (r : K)))
  rw [elimination_ratCast, hc, Option.map_some]

end JointGeometry.WeightedPSD
