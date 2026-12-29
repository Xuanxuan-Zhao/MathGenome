import MathGenome.SingleVariableAnalysis.PowerSeries

open SingleVariableAnalysis Filter
open SingleVariableAnalysis.PowerSeriesDifferentiation

namespace FourVolumes.AN01

noncomputable def realDerivativeCoefficients (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  (n + 1 : ℝ) * a (n + 1)

theorem realPowerSeriesHasSum_iff (a : ℕ → ℝ) (c x S : ℝ) :
    RealPowerSeriesHasSum a c x S ↔ RealSeriesHasSum (fun n => a n * (x - c)^n) S :=
  Iff.rfl

theorem realPowerSeriesRadius_eq (a : ℕ → ℝ) :
    realPowerSeriesRadius a =
      (limsup (fun n : ℕ => ENNReal.ofReal (nonnegativeRoot (n + 1) |a (n + 1)|)) atTop)⁻¹ :=
  rfl

theorem realFormalDerivativeTerm_eq (a : ℕ → ℝ) (c : ℝ) (k : ℕ) (x : ℝ) (n : ℕ) :
    realFormalDerivativeTerm a c k x n = iteratedDeriv k (fun y => a n * (y - c)^n) x := by
  induction k generalizing x with
  | zero => simp [realFormalDerivativeTerm]
  | succ k ih =>
    rw [iteratedDeriv_succ, ← real_term_eq]
    have he : iteratedDeriv k (fun y : ℝ => a n * (y - c)^n) =
        fun y => term a c k y n := by
      funext y
      exact (ih y).symm.trans (real_term_eq a c k n y).symm
    rw [he]
    exact (term_hasDerivAt a c k n x).deriv.symm

theorem realFormalDerivativeTerm_zero_of_lt (a : ℕ → ℝ) (c : ℝ) (k : ℕ)
    (x : ℝ) (n : ℕ) (h : n < k) : realFormalDerivativeTerm a c k x n = 0 := by
  simp [realFormalDerivativeTerm, Nat.descFactorial_of_lt h]

theorem realFormalDerivativeTerm_shift (a : ℕ → ℝ) (c x : ℝ) (n : ℕ) :
    realFormalDerivativeTerm a c 1 x (n + 1) =
      realPowerSeriesTerm (realDerivativeCoefficients a) c x n := by
  simp [realFormalDerivativeTerm, realPowerSeriesTerm, realDerivativeCoefficients]

theorem realPrimitiveCoefficients_zero (a : ℕ → ℝ) :
    realPrimitiveCoefficients a 0 = 0 := rfl

theorem realPrimitiveCoefficients_succ (a : ℕ → ℝ) (n : ℕ) :
    realPrimitiveCoefficients a (n + 1) = a n / (n + 1 : ℝ) := rfl

end FourVolumes.AN01
