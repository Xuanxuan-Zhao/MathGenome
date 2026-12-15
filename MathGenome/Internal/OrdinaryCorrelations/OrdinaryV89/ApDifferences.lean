import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApDifferences
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Fin.Tuple
import Mathlib.Tactic.FieldSimp

open Finset Function Polynomial
open OrdinaryV89.ApDifferencesSpec

namespace OrdinaryV89.ApDifferences

universe u

private theorem binomial_eval {K : Type*} [Field K] (j : ℕ) (x : K) :
    (binomialPolynomial K j).eval x = (descPochhammer K j).eval x / (j.factorial : K) := by
  simp [binomialPolynomial, div_eq_mul_inv, mul_comm]

private theorem binomial_step {K : Type*} [Field K] [CharZero K] (j : ℕ) (x : K) :
    fwdDiff (1 : K) (binomialPolynomial K (j + 1)).eval x =
      (binomialPolynomial K j).eval x := by
  simp only [fwdDiff, binomial_eval]
  have hleft : (descPochhammer K (j + 1)).eval (x + 1) =
      (x + 1) * (descPochhammer K j).eval x := by
    simp [descPochhammer_succ_left, eval_comp]
  rw [hleft, descPochhammer_succ_eval, ← sub_div, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_succ]
  rw [show (x + 1) * (descPochhammer K j).eval x -
      (descPochhammer K j).eval x * (x - (j : K)) =
      (j + 1 : K) * (descPochhammer K j).eval x by ring]
  have hj : (j + 1 : K) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero j)
  field_simp

theorem binomialDifference : ApDifferencesSpec.binomialDifference.{u} := by
  intro K _ _ j x
  exact binomial_step j x

private theorem eq_of_diff_eq {G : Type*} [AddCommGroup G] {f g : ℤ → G}
    (h : fwdDiff (1 : ℤ) f = fwdDiff (1 : ℤ) g) (h0 : f 0 = g 0) : f = g := by
  funext n
  induction n using Int.induction_on with
  | zero => exact h0
  | succ n ih =>
    have hn := congrFun h (n : ℤ)
    change f ((n : ℤ) + 1) - f n = g ((n : ℤ) + 1) - g n at hn
    rw [ih] at hn
    exact sub_left_injective hn
  | pred n ih =>
    have hn := congrFun h (-(n : ℤ) - 1)
    change f (-(n : ℤ) - 1 + 1) - f (-(n : ℤ) - 1) =
      g (-(n : ℤ) - 1 + 1) - g (-(n : ℤ) - 1) at hn
    rw [sub_add_cancel, ih] at hn
    exact sub_right_injective hn

theorem integerUniqueness : ApDifferencesSpec.integerUniqueness.{u} := by
  intro G _ f g d
  induction d generalizing f g with
  | zero =>
    intro hf hg h
    exact eq_of_diff_eq (by simpa using hf.trans hg.symm) (by simpa using h 0 (by simp))
  | succ d ih =>
    intro hf hg h
    apply eq_of_diff_eq _ (by simpa using h 0 (by simp))
    apply ih
    · simpa only [iterate_succ_apply] using hf
    · simpa only [iterate_succ_apply] using hg
    · intro m hm
      simp only [fwdDiff]
      rw [← Int.natCast_succ, h (m + 1) (Nat.succ_le_succ hm), h m (Nat.le_succ_of_le hm)]

private noncomputable def newtonSum {K : Type*} [Field K]
    (d : ℕ) (f : ℤ → K) (n : ℤ) : K :=
  ∑ j ∈ range (d + 1),
    (binomialPolynomial K j).eval (n : K) * (fwdDiff (1 : ℤ))^[j] f 0

private theorem newtonSum_at_zero {K : Type*} [Field K] (d : ℕ) (f : ℤ → K) :
    newtonSum d f 0 = f 0 := by
  rw [newtonSum, sum_range_succ']
  simp [binomial_eval]

private theorem newtonSum_diff {K : Type*} [Field K] [CharZero K] (d : ℕ) (f : ℤ → K) :
    fwdDiff (1 : ℤ) (newtonSum (d + 1) f) = newtonSum d (fwdDiff (1 : ℤ) f) := by
  funext n
  simp only [fwdDiff, newtonSum, Int.cast_add, Int.cast_one]
  simp only [sum_range_succ' (n := d + 1)]
  simp only [binomial_eval (j := 0), descPochhammer_zero, eval_one, Nat.factorial_zero,
    Nat.cast_one, div_one, one_mul, add_sub_add_right_eq_sub]
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [← sub_mul]
  rw [show (binomialPolynomial K (j + 1)).eval ((n : K) + 1) -
    (binomialPolynomial K (j + 1)).eval (n : K) =
      (binomialPolynomial K j).eval (n : K) from binomial_step j (n : K)]
  rw [iterate_succ_apply]

private theorem integer_newton {K : Type*} [Field K] [CharZero K] (d : ℕ) (f : ℤ → K)
    (hf : (fwdDiff (1 : ℤ))^[d + 1] f = 0) : f = newtonSum d f := by
  induction d generalizing f with
  | zero =>
    apply eq_of_diff_eq _ (newtonSum_at_zero 0 f).symm
    have hf' : fwdDiff (1 : ℤ) f = 0 := by simpa using hf
    rw [hf']
    funext n
    simp [fwdDiff, newtonSum, binomial_eval]
  | succ d ih =>
    apply eq_of_diff_eq _ (newtonSum_at_zero (d + 1) f).symm
    rw [newtonSum_diff]
    apply ih
    simpa only [iterate_succ_apply] using hf

theorem integerNewton : ApDifferencesSpec.integerNewton.{u} := by
  intro K _ _ f d hf n
  exact congrFun (integer_newton d f hf) n

private theorem integer_eval_diff {K : Type*} [Field K] [CharZero K]
    (f : K → K) (j : ℕ) (n : ℤ) :
    (fwdDiff (1 : ℤ))^[j] (fun m : ℤ => f (m : K)) n =
      (fwdDiff (1 : K))^[j] f (n : K) := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih =>
    simp only [iterate_succ_apply', fwdDiff, ih, Int.cast_add, Int.cast_one]

theorem polynomialNewton : ApDifferencesSpec.polynomialNewton.{u} := by
  intro K _ _ P d hd x
  let Q : K[X] := ∑ j ∈ range (d + 1),
    C ((fwdDiff (1 : K))^[j] P.eval 0) * binomialPolynomial K j
  have hQ (y : K) : Q.eval y = ∑ j ∈ range (d + 1),
      (binomialPolynomial K j).eval y * (fwdDiff (1 : K))^[j] P.eval 0 := by
    simp [Q, eval_finsetSum, mul_comm]
  have hn : (fwdDiff (1 : ℤ))^[d + 1] (fun n : ℤ => P.eval (n : K)) = 0 := by
    funext n
    rw [integer_eval_diff P.eval, P.fwdDiff_iter_eq_zero_of_degree_lt (Nat.lt_succ_of_le hd)]
    rfl
  have hPQ : P = Q := by
    apply P.eq_of_infinite_eval_eq Q
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := K))).mono
    rintro _ ⟨m, rfl⟩
    change P.eval (m : K) = Q.eval (m : K)
    rw [hQ]
    have hm := congrFun (integer_newton d (fun n : ℤ => P.eval (n : K)) hn) (m : ℤ)
    simpa only [newtonSum, integer_eval_diff P.eval, Int.cast_zero, Int.cast_natCast] using hm
  exact (congrArg (Polynomial.eval x) hPQ).trans (hQ x)

private theorem diff_restrict {A B G : Type*} [AddCommMonoid A] [AddCommMonoid B]
    [AddCommGroup G] (e : A → B) (a : A) (b : B)
    (he : ∀ x, e (x + a) = e x + b) (j : ℕ) (f : B → G) (x : A) :
    (fwdDiff a)^[j] (fun y => f (e y)) x = (fwdDiff b)^[j] f (e x) := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih => simp only [iterate_succ_apply', fwdDiff, ih, he]

private theorem diff_commute {A G : Type*} [AddCommMonoid A] [AddCommGroup G] (a b : A) :
    Function.Commute (fwdDiff a : (A → G) → A → G) (fwdDiff b) := by
  intro f
  funext x
  simp only [fwdDiff, add_right_comm x a b]
  abel

private theorem head_diff {G : Type*} [AddCommGroup G] {r : ℕ}
    (j : ℕ) (f : (Fin (r + 1) → ℤ) → G) (y : Fin r → ℤ) (t : ℤ) :
    (fwdDiff (1 : ℤ))^[j] (fun s => f (Fin.cons s y)) t =
      (fwdDiff (Pi.single (0 : Fin (r + 1)) (1 : ℤ)))^[j] f (Fin.cons t y) := by
  apply diff_restrict (fun s => Fin.cons s y) 1 _ _ j f t
  intro s
  ext k
  cases k using Fin.cases <;> simp

private theorem tail_diff {G : Type*} [AddCommGroup G] {r : ℕ}
    (i : Fin r) (j : ℕ) (f : (Fin (r + 1) → ℤ) → G) (t : ℤ) (y : Fin r → ℤ) :
    (fwdDiff (Pi.single i (1 : ℤ)))^[j] (fun z => f (Fin.cons t z)) y =
      (fwdDiff (Pi.single i.succ (1 : ℤ)))^[j] f (Fin.cons t y) := by
  apply diff_restrict (Fin.cons t) _ _ _ j f y
  intro z
  ext k
  cases k using Fin.cases with
  | zero => simp
  | succ k =>
    by_cases h : k = i
    · subst k
      simp
    · simp [Pi.single_eq_of_ne, h]

theorem coordinateNewton : ApDifferencesSpec.coordinateNewton.{u} := by
  intro K _ _ r
  induction r with
  | zero =>
    intro f d _ x
    let : Unique (∀ i : Fin 0, Fin (d i + 1)) :=
      ⟨⟨fun i => i.elim0⟩, fun a => funext fun i => i.elim0⟩
    simp only [Fintype.sum_unique, Finset.univ_eq_empty, Finset.prod_empty,
      one_mul, mixedDifference]
    exact congrArg f (Subsingleton.elim x 0)
  | succ r ih =>
    intro f d hf x
    let y : Fin r → ℤ := Fin.tail x
    let B (i : Fin (r + 1)) (j : ℕ) := (binomialPolynomial K j).eval (x i : K)
    let g (j : ℕ) (z : Fin r → ℤ) :=
      (fwdDiff (1 : ℤ))^[j] (fun t => f (Fin.cons t z)) 0
    have hg (j : ℕ) (i : Fin r) : (fwdDiff (Pi.single i (1 : ℤ)))^[d i.succ + 1] (g j) = 0 := by
      funext z
      simp only [g, head_diff]
      rw [tail_diff]
      have hc := (diff_commute (A := Fin (r + 1) → ℤ) (G := K) (Pi.single i.succ (1 : ℤ))
        (Pi.single (0 : Fin (r + 1)) (1 : ℤ))).iterate_iterate (d i.succ + 1) j
      rw [hc.eq f, hf i.succ]
      simp [fwdDiff_iter_eq_sum_shift]
    have hx : f x = ∑ j : Fin (d 0 + 1), B 0 j.val * g j.val y := by
      have hhead : (fwdDiff (1 : ℤ))^[d 0 + 1] (fun t => f (Fin.cons t y)) = 0 := by
        funext t
        rw [head_diff, hf 0]
        rfl
      have hh := congrFun (integer_newton (d 0) (fun t => f (Fin.cons t y)) hhead) (x 0)
      rw [Fin.sum_univ_eq_sum_range (fun j => B 0 j * g j y)]
      simpa [y, newtonSum, B, g] using hh
    have htail (j : ℕ) : g j y =
        ∑ a : (∀ i : Fin r, Fin (d i.succ + 1)),
          (∏ i, B i.succ (a i).val) * mixedDifference (fun i => (a i).val) (g j) 0 := by
      exact ih (g j) (fun i => d i.succ) (hg j) y
    rw [hx]
    simp_rw [htail, mul_sum]
    rw [← Fintype.sum_prod_type (fun p : Fin (d 0 + 1) × (∀ i : Fin r, Fin (d i.succ + 1)) =>
      B 0 p.1.val * ((∏ i, B i.succ (p.2 i).val) *
        mixedDifference (fun i => (p.2 i).val) (g p.1.val) 0))]
    apply Fintype.sum_equiv (Fin.consEquiv (fun i => Fin (d i + 1)))
    intro a
    simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, Fin.prod_univ_succ,
      mixedDifference, B, g, mul_assoc]
    rfl

end OrdinaryV89.ApDifferences
