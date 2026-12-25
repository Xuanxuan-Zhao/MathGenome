import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_D03_04_Lower
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_D03_04_Estimates
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Convex.Deriv

namespace JointGeometry.CubeDegree

open MvPolynomial Set

private theorem degree_pos_of_representation {ε : ℝ} {r : ℕ}
    {s₀ s₁ s₂ : MvPolynomial (Fin 2) ℝ} (h : BoundedSquareRepresentation ε r s₀ s₁ s₂) :
    1 ≤ r := by
  by_contra! hr
  have hr₀ : r = 0 := by omega
  obtain ⟨_, _, _, heq, hd₀, hd₁, hd₂⟩ := h
  have hz₀ : s₀.totalDegree = 0 := by omega
  have hz₁ : (squareGenerator 0 * s₁).totalDegree = 0 := by omega
  have hz₂ : (squareGenerator 1 * s₂).totalDegree = 0 := by omega
  rw [totalDegree_eq_zero_iff_eq_C] at hz₀ hz₁ hz₂
  rw [hz₂, hz₀, hz₁] at heq
  have ev (t : ℝ) := congrArg (MvPolynomial.eval (fun _ => t)) heq
  have ev₀ := ev 0
  have ev₁ := ev 1
  norm_num only [map_add, map_mul, eval_squareGenerator, eval_C, zero_pow, one_pow,
    sub_zero, sub_self, one_mul, zero_mul, zero_add, Nat.ofNat_pos] at ev₀ ev₁
  linarith

private theorem diagonal_lower {ε δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    (hsq : δ ^ 2 = ε) {r : ℕ} {s₀ s₁ s₂ : MvPolynomial (Fin 2) ℝ}
    (h : BoundedSquareRepresentation ε r s₀ s₁ s₂) :
    2 * δ / 3 ≤ (diagonalRestriction s₁).eval δ := by
  obtain ⟨hs₀, hs₁, hs₂, heq, _, _, _⟩ := h
  let x : Fin 2 → ℝ := fun i => if i = 0 then 1 + δ else 1 - δ
  rw [eval_diagonalRestriction]
  change 2 * δ / 3 ≤ MvPolynomial.eval x s₁
  have hev := congrArg (MvPolynomial.eval x) heq
  simp only [map_add, map_mul, eval_C, eval_squareGenerator] at hev
  have hx₀ : x 0 = 1 + δ := by simp [x]
  have hx₁ : x 1 = 1 - δ := by norm_num [x]
  rw [hx₀, hx₁, ← hsq] at hev
  have hleft : (1 - (1 + δ) ^ 2) * (1 - (1 - δ) ^ 2) + δ ^ 2 ≤ -2 * δ ^ 2 := by
    have hδsq : δ ^ 2 ≤ 1 := by nlinarith [mul_nonneg hδ.le (show 0 ≤ 1 - δ by linarith)]
    nlinarith only [mul_nonneg (sq_nonneg δ) (sub_nonneg.mpr hδsq)]
  have hg₂ : 0 ≤ 1 - (1 - δ) ^ 2 := by
    nlinarith only [mul_nonneg hδ.le (show 0 ≤ 2 - δ by linarith)]
  have hs₁x := eval_sumOfSquares_nonneg hs₁ x
  have hprod : 2 * δ ^ 2 ≤ (3 * δ) * MvPolynomial.eval x s₁ := by
    have hcoef : 2 * δ + δ ^ 2 ≤ 3 * δ := by
      nlinarith only [mul_nonneg hδ.le (show 0 ≤ 1 - δ by linarith)]
    have hmul := mul_le_mul_of_nonneg_right hcoef hs₁x
    nlinarith only [hev, hleft, hmul, eval_sumOfSquares_nonneg hs₀ x,
      mul_nonneg hg₂ (eval_sumOfSquares_nonneg hs₂ x)]
  exact (mul_le_mul_iff_left₀ (show 0 < 3 * δ by positivity)).mp (by
    calc
      (2 * δ / 3) * (3 * δ) = 2 * δ ^ 2 := by ring
      _ ≤ MvPolynomial.eval x s₁ * (3 * δ) := by
        simpa only [mul_comm (MvPolynomial.eval x s₁) (3 * δ)] using hprod)

/-- The chord of a quadratic correction bounds the symmetric second difference. -/
private theorem symmetric_eval_bound (q : Polynomial ℝ) {δ M : ℝ} (hδ : 0 ≤ δ)
    (hsecond : ∀ t : ℝ, |t| ≤ δ → |q.derivative.derivative.eval t| ≤ M)
    (hneg : 0 ≤ q.eval (-δ)) :
    q.eval δ ≤ 2 * q.eval 0 + M * δ ^ 2 := by
  let p : Polynomial ℝ := Polynomial.C (M / 2) * Polynomial.X ^ 2 - q
  have hderiv : deriv (fun t => p.eval t) = fun t => p.derivative.eval t :=
    funext fun t => p.deriv
  have hconv : ConvexOn ℝ (Icc (-δ) δ) (fun t => p.eval t) := by
    apply convexOn_of_deriv2_nonneg (convex_Icc _ _) p.continuous.continuousOn
      p.differentiableOn
    · rw [hderiv]
      exact p.derivative.differentiableOn
    · intro t ht
      have ht' : t ∈ Icc (-δ) δ := interior_subset ht
      have hsecond' := (abs_le.mp (hsecond t (abs_le.mpr ht'))).2
      rw [Function.iterate_succ_apply', Function.iterate_one, hderiv, p.derivative.deriv]
      simp [p]
      linarith
  have hchord := hconv.2
  have hmid := hchord (x := -δ) (y := δ)
    (show -δ ∈ Icc (-δ) δ from ⟨le_rfl, by linarith⟩)
    (show δ ∈ Icc (-δ) δ from ⟨by linarith, le_rfl⟩)
    (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  simp only [smul_eq_mul, show (1 / 2 : ℝ) * -δ + 1 / 2 * δ = 0 by ring] at hmid
  simp [p] at hmid
  nlinarith only [hmid, hneg]

/-- The bivariate representation forces a uniform degree lower bound. -/
theorem squareDegreeLowerBound : Expected.squareDegreeLowerBound := by
  obtain ⟨C₂, C₃, hC₂, hC₃, hEst⟩ := diagonalEstimates
  let K : ℝ := 1 + 3 / 2 * (2 * C₃ + C₂)
  have hK : 1 ≤ K := by dsimp [K]; linarith
  let D : ℝ := K ^ (1 / 4 : ℝ)
  have hD : 0 < D := Real.rpow_pos_of_pos (by linarith) _
  have hDpow : D ^ 4 = K := by
    dsimp [D]
    rw [← Real.rpow_mul_natCast (by linarith : 0 ≤ K)]
    norm_num
  refine ⟨D⁻¹, inv_pos.mpr hD, ?_⟩
  intro ε r s₀ s₁ s₂ hε hε' hRep
  have hr := degree_pos_of_representation hRep
  have hr₁ : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hr₂ : (r : ℝ) ^ 2 ≤ (r : ℝ) ^ 4 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hr₁ 2
    rw [one_pow] at h
    nlinarith only [mul_nonneg (sq_nonneg (r : ℝ)) (sub_nonneg.mpr h)]
  let δ := Real.sqrt ε
  have hδ : 0 < δ := Real.sqrt_pos_of_pos hε
  have hδsq : δ ^ 2 = ε := Real.sq_sqrt hε.le
  have hδ' : δ ≤ 1 / 2 := (Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num; exact hε'⟩)
  have hscaled : 1 ≤ K * (r : ℝ) ^ 4 * δ := by
    by_cases hsmall : (r : ℝ) * Real.sqrt δ ≤ 1
    · obtain ⟨hsecond, _, hcorner⟩ := hEst ε r s₀ s₁ s₂ hε hε' hr hRep hsmall
      let q := diagonalRestriction s₁
      have hneg : 0 ≤ q.eval (-δ) := by
        rw [show q = diagonalRestriction s₁ from rfl, eval_diagonalRestriction]
        exact eval_sumOfSquares_nonneg hRep.2.1 _
      have hupper := symmetric_eval_bound q hδ.le hsecond hneg
      have hlower := diagonal_lower hδ hδ' hδsq hRep
      have hcorner' : q.eval 0 ≤ C₃ * δ ^ 2 * (r : ℝ) ^ 4 := by
        rw [hδsq]
        exact hcorner.trans (mul_le_mul_of_nonneg_left hr₂ (by positivity))
      have hbound : 2 * δ / 3 ≤ (2 * C₃ + C₂) * (r : ℝ) ^ 4 * δ ^ 2 := by
        change 2 * δ / 3 ≤ q.eval δ at hlower
        nlinarith only [hlower, hupper, hcorner']
      have hcancel := (mul_le_mul_iff_left₀ hδ).mp (show
          (2 / 3 : ℝ) * δ ≤ ((2 * C₃ + C₂) * (r : ℝ) ^ 4 * δ) * δ by
        convert hbound using 1 <;> ring)
      dsimp [K]
      nlinarith only [hcancel, mul_nonneg (pow_nonneg (Nat.cast_nonneg r) 4) hδ.le]
    · have hlarge : 1 ≤ (r : ℝ) * Real.sqrt δ := le_of_lt (lt_of_not_ge hsmall)
      have hlargeSq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hlarge 2
      rw [mul_pow, Real.sq_sqrt hδ.le, one_pow] at hlargeSq
      calc
        1 ≤ (r : ℝ) ^ 2 * δ := hlargeSq
        _ ≤ (r : ℝ) ^ 4 * δ := mul_le_mul_of_nonneg_right hr₂ hδ.le
        _ ≤ K * (r : ℝ) ^ 4 * δ := by
          exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) hK) hδ.le
  have hεpow : (ε ^ (-(1 / 8 : ℝ))) ^ 4 = δ⁻¹ := by
    rw [← Real.rpow_mul_natCast hε.le, show -(1 / 8 : ℝ) * (4 : ℕ) = -(1 / 2 : ℝ)
      by norm_num, Real.rpow_neg hε.le, ← Real.sqrt_eq_rpow]
  have hpow : (ε ^ (-(1 / 8 : ℝ))) ^ 4 ≤ (D * (r : ℝ)) ^ 4 := by
    rw [hεpow, mul_pow, hDpow, ← one_div]
    exact (div_le_iff₀ hδ).mpr hscaled
  have hroot : ε ^ (-(1 / 8 : ℝ)) ≤ D * (r : ℝ) :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 4 ≠ 0)).mp hpow
  rw [inv_mul_eq_div]
  exact (div_le_iff₀ hD).mpr (by simpa [mul_comm] using hroot)

end JointGeometry.CubeDegree
