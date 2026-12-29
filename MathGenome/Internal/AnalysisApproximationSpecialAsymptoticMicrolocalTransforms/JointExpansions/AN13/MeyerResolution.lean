import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.MeyerResolution
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.DyadicNorms

open MeasureTheory Specs.AN06.Fourier Specs.FourierAN06.Scales
open Specs.JointExpansions.AN13
open scoped ENNReal FourierTransform ComplexConjugate
namespace JointExpansions.AN13
variable {d : ℕ}
local notation "D" => Specs.AN06.FunctionSpaces.dyadicTest
local notation "S" => Specs.AN06.FunctionSpaces.dyadicSymbol

private theorem delta_eq (c : DyadicCutoff d) (j : ℕ) (f : Specs.AN06.Fourier.L2 d)
    (x : Euclidean d) :
    delta c j f x = 𝓕 (Lp.toTemperedDistribution f) (D c j x) := by
  rw [Lp.fourier_toTemperedDistribution_eq, Lp.toTemperedDistribution_apply]
  rfl

private theorem real_kernel (c : DyadicCutoff d) (j : ℕ) (x y : Euclidean d) :
    conj ((𝓕 (D c j x)) y) = (𝓕 (D c j x)) y := by
  have he (ξ : Euclidean d) : S c j (-ξ) = S c j ξ := by
    cases j with
    | zero => exact c.even ξ
    | succ k =>
      simp only [Specs.AN06.FunctionSpaces.dyadicSymbol, smul_neg, c.even _]
  have hs (ξ : Euclidean d) : conj (D c j x (-ξ)) = D c j x ξ := by
    rw [AN06.FunctionSpaces.dyadicTest_apply, AN06.FunctionSpaces.dyadicTest_apply,
      map_mul, ← Complex.exp_conj]
    simp [AN06.Fourier.dot, Specs.AN06.Fourier.dot, AN06.FunctionSpaces.dyadicSymbol, he, map_ofNat]
  rw [SchwartzMap.fourier_coe, Real.fourier_eq', ← integral_conj]
  rw [← integral_neg_eq_self (fun ξ => conj (_ : ℂ)) volume]
  apply integral_congr_ae
  filter_upwards with ξ
  rw [smul_eq_mul, map_mul, hs]
  simp [smul_eq_mul, ← Complex.exp_conj, map_ofNat]

theorem meyerResolution : meyerResolutionType := by
  intro d hd χ smooth even one zero
  have hc : HasCompactSupport χ := by
    apply HasCompactSupport.intro (isCompact_closedBall (0 : Euclidean d) 2)
    intro ξ h
    exact zero ξ (le_of_not_ge (by simpa [Metric.mem_closedBall] using h))
  let c : DyadicCutoff d := ⟨χ, smooth, hc, even, one, zero⟩
  let r : InhomogeneousResolution d := ⟨canonicalLow c, canonicalAnnular c,
    FourierAN06.Scales.canonicalInhomogeneous_partition c⟩
  have hb (f : Specs.AN06.Fourier.L2 d) (j : ℕ) :
      inhomogeneousBlockFun r j (Lp.toTemperedDistribution f) = delta c j f := by
    rw [(FourierAN06.Scales.canonicalInhomogeneous_block_matches c r rfl rfl j).2]
    exact funext fun x => (delta_eq c j f x).symm
  refine ⟨c, r, rfl, rfl, rfl, hb, ?_, ?_⟩
  · intro f s τ hτ hτ'
    simp only [inhomogeneousBesovNorm, besovExpression, dyadicWeight, Int.cast_natCast, hb]
  · intro f F
    have hF : ∀ᵐ x ∂volume, F x = (f x : ℂ) := Complex.ofRealCLM.coeFn_compLp f
    refine ⟨hF, Lp.fourier_toTemperedDistribution_eq F, ?_⟩
    intro j x
    rw [delta_eq, TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply,
      ← integral_conj]
    apply integral_congr_ae
    filter_upwards [hF] with y hy
    simp only [smul_eq_mul, hy, map_mul, Complex.conj_ofReal, real_kernel]

end JointExpansions.AN13
