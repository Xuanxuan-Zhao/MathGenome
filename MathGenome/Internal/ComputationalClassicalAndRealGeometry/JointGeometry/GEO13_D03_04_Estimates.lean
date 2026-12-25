import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_D03_04_Estimates
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_D03_03
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Cones
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

namespace JointGeometry.CubeDegree

open MarkovBox MvPolynomial Set
open Polynomial.Chebyshev

theorem eval_sumOfSquares_nonneg {p : MvPolynomial (Fin 2) ℝ}
    (hp : p ∈ GEO13.sumOfSquares (MvPolynomial (Fin 2) ℝ)) (x : Fin 2 → ℝ) :
    0 ≤ MvPolynomial.eval x p := by
  obtain ⟨m, q, rfl⟩ := hp
  simp only [map_sum, map_pow]
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

@[simp] theorem eval_squareGenerator (x : Fin 2 → ℝ) (i : Fin 2) :
    MvPolynomial.eval x (squareGenerator i) = 1 - x i ^ 2 := by
  simp [squareGenerator]

theorem eval_diagonalRestriction (p : MvPolynomial (Fin 2) ℝ) (t : ℝ) :
    (diagonalRestriction p).eval t =
      MvPolynomial.eval (fun i => if i = 0 then 1 + t else 1 - t) p := by
  change Polynomial.evalRingHom t (diagonalRestriction p) = _
  rw [diagonalRestriction, MvPolynomial.hom_eval₂]
  have hC : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℝ := by
    ext c
    simp
  rw [hC, MvPolynomial.eval₂_id]
  refine congrArg (fun x => MvPolynomial.eval x p) ?_
  funext i
  split <;> simp

theorem derivative_diagonalRestriction (p : MvPolynomial (Fin 2) ℝ) :
    (diagonalRestriction p).derivative =
      diagonalRestriction (pderiv 0 p) - diagonalRestriction (pderiv 1 p) := by
  let D := MvPolynomial.eval₂Hom Polynomial.C (fun i : Fin 2 =>
    if i = 0 then (1 : Polynomial ℝ) + Polynomial.X else 1 - Polynomial.X)
  change (D p).derivative = D (pderiv 0 p) - D (pderiv 1 p)
  induction p using MvPolynomial.induction_on with
  | C c => simp [D]
  | add p q hp hq =>
    simp only [map_add, hp, hq]
    ring
  | mul_X p i hp =>
    rw [map_mul, Polynomial.derivative_mul, hp, pderiv_mul, pderiv_mul,
      map_add, map_add, map_mul, map_mul, map_mul, map_mul]
    fin_cases i
    · simp [D, pderiv_X_of_ne (show (0 : Fin 2) ≠ 1 by decide)]
      ring
    · simp [D, pderiv_X_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
      ring

private theorem diagonalSecondDerivativeBound
    (p : MvPolynomial (Fin 2) ℝ) (t M : ℝ)
    (h : ∀ i j : Fin 2,
      |MvPolynomial.eval (fun k => if k = 0 then 1 + t else 1 - t)
        (pderiv i (pderiv j p))| ≤ M) :
    |(diagonalRestriction p).derivative.derivative.eval t| ≤ 4 * M := by
  rw [derivative_diagonalRestriction, map_sub, derivative_diagonalRestriction,
    derivative_diagonalRestriction]
  simp only [Polynomial.eval_sub, eval_diagonalRestriction]
  refine (abs_sub _ _).trans ?_
  have h₀ := (abs_sub _ _).trans (add_le_add (h 0 0) (h 1 0))
  have h₁ := (abs_sub _ _).trans (add_le_add (h 0 1) (h 1 1))
  linarith

private theorem chebyshevNearOne {δ x : ℝ} {r : ℕ}
    (hr : (r : ℝ) * Real.sqrt δ ≤ 1) (hx : 1 ≤ x) (hx' : x ≤ 1 + 4 * δ) :
    ((T ℝ (r : ℤ)).eval x) ^ 2 ≤ Real.cosh (Real.sqrt 8) ^ 2 := by
  let u := Real.arcosh x
  have hu : 0 ≤ u := Real.arcosh_nonneg hx
  have hcosh : Real.cosh u = x := Real.cosh_arcosh hx
  have hsinh := Real.self_le_sinh_iff.mpr (show 0 ≤ u / 2 by positivity)
  have hsinhSq : (u / 2) ^ 2 ≤ Real.sinh (u / 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsinh 2
  have hxSq : u ^ 2 ≤ 8 * δ := by
    have heq := Real.cosh_two_mul (x := u / 2)
    rw [show 2 * (u / 2) = u by ring, hcosh] at heq
    have hId := Real.cosh_sq_sub_sinh_sq (u / 2)
    linarith
  have huBound : u ≤ Real.sqrt 8 * Real.sqrt δ := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8), ← Real.sqrt_sq hu]
    exact Real.sqrt_le_sqrt hxSq
  have hrBound : (r : ℝ) * u ≤ Real.sqrt 8 := calc
    _ ≤ (r : ℝ) * (Real.sqrt 8 * Real.sqrt δ) :=
      mul_le_mul_of_nonneg_left huBound (Nat.cast_nonneg _)
    _ = Real.sqrt 8 * ((r : ℝ) * Real.sqrt δ) := by ring
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left hr (Real.sqrt_nonneg 8)
  rw [← hcosh, chebyshevCosh r u]
  apply pow_le_pow_left₀ (Real.cosh_pos _).le _ 2
  apply Real.cosh_le_cosh.mpr
  rwa [abs_of_nonneg (by positivity), abs_of_nonneg (Real.sqrt_nonneg _)]

private theorem eval_representation {ε : ℝ} {s₀ s₁ s₂ : MvPolynomial (Fin 2) ℝ}
    (heq : squareGenerator 0 * squareGenerator 1 + C ε =
      s₀ + squareGenerator 0 * s₁ + squareGenerator 1 * s₂)
    (x : Fin 2 → ℝ) :
    (1 - x 0 ^ 2) * (1 - x 1 ^ 2) + ε =
      MvPolynomial.eval x s₀ + (1 - x 0 ^ 2) * MvPolynomial.eval x s₁ +
        (1 - x 1 ^ 2) * MvPolynomial.eval x s₂ := by
  simpa using congrArg (fun p => MvPolynomial.eval x p) heq

private theorem innerSquareBound {ε δ a : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    (hε : δ ^ 2 = ε) (ha : 0 ≤ a) (haSq : a ^ 2 = 1 - δ)
    {s₀ s₁ s₂ : MvPolynomial (Fin 2) ℝ}
    (hs₀ : s₀ ∈ GEO13.sumOfSquares (MvPolynomial (Fin 2) ℝ))
    (hs₁ : s₁ ∈ GEO13.sumOfSquares (MvPolynomial (Fin 2) ℝ))
    (hs₂ : s₂ ∈ GEO13.sumOfSquares (MvPolynomial (Fin 2) ℝ))
    (heq : squareGenerator 0 * squareGenerator 1 + C ε =
      s₀ + squareGenerator 0 * s₁ + squareGenerator 1 * s₂) :
    squareSupNorm a s₁ ≤ 2 := by
  apply squareSupNorm_le ha
  intro x hx
  have hcoord (i : Fin 2) : δ ≤ 1 - x i ^ 2 := by
    have hs := pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr (mem_square_iff.mp hx i)) 2
    rw [sq_abs, haSq] at hs
    linarith
  have hx0 : 0 < 1 - x 0 ^ 2 := hδ.trans_le (hcoord 0)
  have hy0 : 0 ≤ 1 - x 1 ^ 2 := hδ.le.trans (hcoord 1)
  have hsmall : ε ≤ 1 - x 0 ^ 2 := by
    have hδSq : δ ^ 2 ≤ δ := by nlinarith [mul_nonneg hδ.le (show 0 ≤ 1 - δ by linarith)]
    exact (hε ▸ hδSq).trans (hcoord 0)
  have hterm : (1 - x 0 ^ 2) * MvPolynomial.eval x s₁ ≤
      (1 - x 0 ^ 2) * (1 - x 1 ^ 2) + ε := by
    linarith [eval_representation heq x, eval_sumOfSquares_nonneg hs₀ x,
      mul_nonneg hy0 (eval_sumOfSquares_nonneg hs₂ x)]
  rw [abs_of_nonneg (eval_sumOfSquares_nonneg hs₁ x)]
  apply le_of_mul_le_mul_left _ hx0
  calc
    _ ≤ (1 - x 0 ^ 2) * (1 - x 1 ^ 2) + ε := hterm
    _ ≤ (1 - x 0 ^ 2) * 1 + (1 - x 0 ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (x 1)]) hx0.le) hsmall
    _ = _ := by ring

private theorem cornerBound {ε : ℝ} {r : ℕ} {s₀ s₁ s₂ : MvPolynomial (Fin 2) ℝ}
    (hs₀ : s₀ ∈ GEO13.sumOfSquares (MvPolynomial (Fin 2) ℝ))
    (hs₁ : s₁ ∈ GEO13.sumOfSquares (MvPolynomial (Fin 2) ℝ))
    (heq : squareGenerator 0 * squareGenerator 1 + C ε =
      s₀ + squareGenerator 0 * s₁ + squareGenerator 1 * s₂)
    (hdegree : (squareGenerator 0 * s₁).totalDegree ≤ r) :
    0 ≤ (diagonalRestriction s₁).eval 0 ∧
      (diagonalRestriction s₁).eval 0 ≤ (1 / 2 : ℝ) * ε * (r : ℝ) ^ 2 := by
  let x : Fin 2 → ℝ := fun _ => 1
  let p := coordinateSlice 0 x (squareGenerator 0 * s₁)
  have hp : p.natDegree ≤ r := (coordinateSliceDegree _ _ _).trans hdegree
  have hsmall : ∀ t ∈ Icc (-1 : ℝ) 1, |p.eval t| ≤ ε := by
    intro t ht
    let y := Function.update x (0 : Fin 2) t
    have hy0 : y 0 = t := by simp [y]
    have hy1 : y 1 = 1 := by simp [y, x, show (1 : Fin 2) ≠ 0 by decide]
    have hfactor : 0 ≤ 1 - t ^ 2 := by
      have hs := pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ht) 2
      simpa [sq_abs] using sub_nonneg.mpr hs
    have he := eval_representation heq y
    simp [hy0, hy1] at he
    change |(coordinateSlice 0 x (squareGenerator 0 * s₁)).eval t| ≤ ε
    rw [eval_coordinateSlice]
    change |MvPolynomial.eval y (squareGenerator 0 * s₁)| ≤ ε
    rw [map_mul, eval_squareGenerator, hy0,
      abs_of_nonneg (mul_nonneg hfactor (eval_sumOfSquares_nonneg hs₁ y))]
    linarith [eval_sumOfSquares_nonneg hs₀ y]
  have hMarkov := abs_derivative_eval_le (b := 1) (by norm_num) hp hsmall
    (x := 1) (by norm_num : (1 : ℝ) ∈ Icc (-1 : ℝ) 1)
  have hpEq : p = (1 - Polynomial.X ^ 2) * coordinateSlice 0 x s₁ := by
    simp [p, coordinateSlice, squareGenerator]
  have hp' : p.derivative.eval 1 = -2 * MvPolynomial.eval x s₁ := by
    rw [hpEq, Polynomial.derivative_mul, Polynomial.derivative_sub]
    simp [Polynomial.derivative_pow, eval_coordinateSlice, x]
  have hq : (diagonalRestriction s₁).eval 0 = MvPolynomial.eval x s₁ := by
    rw [eval_diagonalRestriction]
    simp [x]
  rw [hp', abs_mul, abs_neg, abs_of_nonneg (eval_sumOfSquares_nonneg hs₁ x),
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), div_one] at hMarkov
  rw [hq]
  exact ⟨eval_sumOfSquares_nonneg hs₁ x, by linarith⟩

/-- Uniform bounds for the diagonal second derivative and the corner value. -/
theorem diagonalEstimates : Expected.diagonalEstimates := by
  let K := Real.cosh (Real.sqrt 8) ^ 2
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨8 * K, 1 / 2, by positivity, by norm_num, ?_⟩
  intro ε r s₀ s₁ s₂ hε hε' _hr hRep δ hsmall q
  obtain ⟨hs₀, hs₁, hs₂, heq, _, hdegree, _⟩ := hRep
  have hδ : 0 < δ := Real.sqrt_pos_of_pos hε
  have hδSq : δ ^ 2 = ε := Real.sq_sqrt hε.le
  have hδ' : δ ≤ 1 / 2 := by
    dsimp [δ]
    exact (Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num; exact hε'⟩)
  let a := Real.sqrt (1 - δ)
  let b := 1 + δ
  have ha : 0 < a := Real.sqrt_pos_of_pos (by linarith)
  have haSq : a ^ 2 = 1 - δ := Real.sq_sqrt (by linarith)
  have ha₁ : a ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hb₁ : 1 ≤ b := by dsimp [b]; linarith
  have hb : 0 < b := zero_lt_one.trans_le hb₁
  have hab := ha₁.trans hb₁
  have haLower : 1 - δ ≤ a := by
    have := mul_le_mul_of_nonneg_left ha₁ ha.le
    nlinarith only [this, haSq]
  have hratio : b / a ≤ 1 + 4 * δ := by
    apply (div_le_iff₀ ha).mpr
    calc
      b ≤ (1 + 4 * δ) * (1 - δ) := by
        dsimp [b]
        nlinarith only [mul_nonneg hδ.le (show 0 ≤ 1 - 2 * δ by linarith)]
      _ ≤ _ := mul_le_mul_of_nonneg_left haLower (by positivity)
  have hCheb : ((T ℝ (r : ℤ)).eval (b / a)) ^ 2 ≤ K :=
    chebyshevNearOne hsmall ((one_le_div ha).mpr hab) hratio
  have hs₁degree : s₁.totalDegree ≤ r := by
    by_cases hzero : s₁ = 0
    · simp [hzero]
    have hg : squareGenerator (0 : Fin 2) ≠ 0 := by
      intro hz
      have hz' := congrArg (fun p => MvPolynomial.eval (fun _ => 0) p) hz
      change MvPolynomial.eval (fun _ => 0) (squareGenerator 0) =
        MvPolynomial.eval (fun _ => 0) 0 at hz'
      rw [eval_squareGenerator, map_zero] at hz'
      norm_num at hz'
    rw [totalDegree_mul_of_isDomain hg hzero] at hdegree
    exact (Nat.le_add_left _ _).trans hdegree
  have hnorm : squareSupNorm b s₁ ≤ 2 * K := calc
    _ ≤ ((T ℝ (r : ℤ)).eval (b / a)) ^ 2 * squareSupNorm a s₁ :=
      squareExtrapolation s₁ r hs₁degree a b ha hab
    _ ≤ ((T ℝ (r : ℤ)).eval (b / a)) ^ 2 * 2 :=
      mul_le_mul_of_nonneg_left (innerSquareBound hδ hδ' hδSq ha.le haSq hs₀ hs₁ hs₂ heq)
        (sq_nonneg _)
    _ ≤ 2 * K := by
      rw [mul_comm (2 : ℝ)]
      exact mul_le_mul_of_nonneg_right hCheb (by norm_num)
  refine ⟨?_, cornerBound hs₀ hs₁ heq hdegree⟩
  intro t ht
  have ht' := abs_le.mp ht
  let x : Fin 2 → ℝ := fun i => if i = 0 then 1 + t else 1 - t
  have hx : x ∈ square b := by
    apply mem_square_iff.mpr
    intro i
    fin_cases i <;> simp [x, b, mem_Icc] <;> constructor <;> linarith [ht'.1, ht'.2]
  calc
    |q.derivative.derivative.eval t| ≤ 4 * (2 * K * (r : ℝ) ^ 4) := by
      apply diagonalSecondDerivativeBound
      intro i j
      calc
        _ ≤ squareSupNorm b (pderiv i (pderiv j s₁)) := abs_eval_le_squareSupNorm _ hx
        _ ≤ (r : ℝ) ^ 4 / b ^ 2 * squareSupNorm b s₁ :=
          secondPartialMarkov b hb r s₁ hs₁degree i j
        _ ≤ (r : ℝ) ^ 4 / b ^ 2 * (2 * K) :=
          mul_le_mul_of_nonneg_left hnorm (by positivity)
        _ ≤ (r : ℝ) ^ 4 * (2 * K) :=
          mul_le_mul_of_nonneg_right (div_le_self (by positivity) (one_le_pow₀ hb₁))
            (by positivity)
        _ = _ := by ring
    _ = (8 * K) * (r : ℝ) ^ 4 := by ring

end JointGeometry.CubeDegree
