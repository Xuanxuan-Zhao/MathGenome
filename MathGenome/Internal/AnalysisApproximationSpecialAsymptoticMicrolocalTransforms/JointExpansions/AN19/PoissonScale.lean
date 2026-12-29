import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.PoissonScale
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.FourierScale
import MathGenome.Internal.HarmonicAnalysis01.AN06.Fourier.PoissonSummation

namespace JointExpansions.AN19.PoissonScale
open Specs.AN06.Fourier.PoissonSummation

theorem dilation_det : Expected.dilation_det := by
  intro n δ _
  rw [LinearMap.det_smul]
  simp

theorem poisson_scale : Expected.poisson_scale := by
  intro n hn b δ hδ
  obtain ⟨hs, hf, _, _, _, he⟩ :=
    AN06.Fourier.PoissonSummation.poisson_summation n hn b δ hδ
  have spatial (k : Fin n → ℤ) : spatialTerm δ b k 0 = b (δ • latticePoint k) := by
    simp [spatialTerm]
  have freq (j : Fin n → ℤ) : fourierTerm δ b j 0 =
      fourier b ((2 * Real.pi / δ) • latticePoint j) := by
    rw [(FourierScale.scaling b _).1, smul_smul, div_eq_mul_inv, ← mul_assoc,
      inv_mul_cancel₀ (show 2 * Real.pi ≠ 0 by positivity), one_mul]
    simp [fourierTerm, Specs.AN06.Fourier.dot]
  exact ⟨by simpa only [spatial] using hs 0,
    by simpa only [freq] using hf 0,
    by simpa only [spatial, freq] using he 0⟩

end JointExpansions.AN19.PoissonScale
