import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Analytic.ShortLog
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CubesDefs
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ShortContradiction

open OrdinaryV89
open LocalUniformity (CubeVertex)
open LocalUniformity.CubeSpec (cornerProduct conjugateAt)
open scoped BigOperators

namespace ShiftLimits.Analytic.ShortLog

/-- Strong aperiodicity gives the logarithmic window test by the short-interval argument. -/
theorem primeImpliesLogarithmic : ShortLogSpec.primeImpliesLogarithmicStatement :=
  OrdinaryV89.ShortContradiction.primeImpliesLogarithmic

/-- For an input vanishing on the positive integers every local cube norm is zero. -/
private theorem localNorm_zero {b : ArithmeticSequence} (hb : ZeroOnPositive b)
    (s m n : ℕ) : A s m b n = 0 := by
  unfold A
  rw [blockGowers_formula]
  have hcorner (i : ℤ) (h : Fin s → ℤ) :
      cornerProduct (fun _ j => zeroExtend b ((n : ℤ) + j)) i h = 0 := by
    unfold cornerProduct
    apply Finset.prod_eq_zero (Finset.mem_univ (∅ : CubeVertex s))
    simp [conjugateAt, zeroExtend_of_zeroOnPositive b hb]
  simp [hcorner, Real.zero_rpow (by positivity : ((2 ^ s : ℝ)⁻¹) ≠ 0)]

theorem zeroLogarithmic : ShortLogSpec.zeroLogarithmicStatement := by
  intro b hb
  unfold ShortLogSpec.logarithmicWindowTest
  intro s _
  simp [logCubeAverage, localNorm_zero hb]

end ShiftLimits.Analytic.ShortLog
