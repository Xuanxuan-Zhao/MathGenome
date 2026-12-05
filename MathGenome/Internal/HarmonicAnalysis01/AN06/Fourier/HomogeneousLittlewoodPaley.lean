import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Fourier.HomogeneousLittlewoodPaley
import MathGenome.Internal.HarmonicAnalysis01.AN06.Fourier.HomogeneousProjections
import MathGenome.Internal.FourierSobolev.P102.U3.LittlewoodPaley

open MeasureTheory
open scoped ENNReal NNReal

namespace AN06.Fourier.HomogeneousLittlewoodPaley

open HomogeneousProjections (cutoff_partition projection_eq_convolution)
open P102.U2.CZLpData (Exponent)
open P102.U3.Mihlin (annulus)
open P102.U3.LittlewoodPaley (infiniteSquare)

noncomputable section

abbrev squareFunction := @Specs.AN06.Fourier.HomogeneousLittlewoodPaley.squareFunction

theorem littlewood_paley :
    Specs.AN06.Fourier.HomogeneousLittlewoodPaley.littlewoodPaleyType := by
  intro d hd χ hχ p hp
  let exponent : Exponent := ⟨ENNReal.ofReal p, by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hp)).2 hp,
    ENNReal.ofReal_lt_top⟩
  obtain ⟨hCutoff, hPartition⟩ := cutoff_partition hd χ hχ
  obtain ⟨c, B, hc, hcB, hUpper, hLower⟩ :=
    P102.U3.LittlewoodPaley.littlewood_paley d hd χ hCutoff hPartition exponent
  let C : ℝ≥0 := max B c⁻¹
  have hBC : B ≤ C := le_max_left _ _
  have hInv : (C : ℝ≥0∞)⁻¹ ≤ c := by
    have h : ((c : ℝ≥0∞)⁻¹) ≤ (C : ℝ≥0∞) := by
      rw [← ENNReal.coe_inv hc.ne']
      exact ENNReal.coe_le_coe.2 (le_max_right _ _)
    simpa only [inv_inv] using ENNReal.inv_le_inv.mpr h
  refine ⟨C, hc.trans_le (hcB.trans hBC), ?_⟩
  intro f hf
  let S := infiniteSquare exponent (annulus χ) (hf.toLp f)
  obtain ⟨_, hMeas, hFinite, hMem, hBound⟩ := hUpper (hf.toLp f)
  have hBlocks (j : ℤ) := projection_eq_convolution hd χ hχ exponent j f hf
  -- The common full-measure set works for every integer scale.
  have hSquare : S =ᵐ[volume] squareFunction χ f := by
    filter_upwards [ae_all_iff.mpr (fun j => (hBlocks j).2)] with x hx
    change (∑' j : ℤ, ‖P102.U3.LittlewoodPaley.projection exponent
      (annulus χ) j (hf.toLp f) x‖ₑ ^ (2 : ℕ)) ^ (1 / 2 : ℝ) = _
    unfold squareFunction Specs.AN06.Fourier.HomogeneousLittlewoodPaley.squareFunction
    simp only [hx]
  have hMemConvolution :
      MemLp (fun x => (squareFunction χ f x).toReal) (ENNReal.ofReal p) volume :=
    hMem.ae_eq (hSquare.fun_comp ENNReal.toReal)
  have hNorm : eLpNorm (fun x => (squareFunction χ f x).toReal) (ENNReal.ofReal p) volume =
      eLpNorm S exponent.val volume := by
    apply eLpNorm_congr_enorm_ae hMemConvolution.aestronglyMeasurable hMeas.aestronglyMeasurable
    filter_upwards [hSquare, hFinite] with x hx hfin
    rw [← hx, Real.enorm_toReal hfin.ne, enorm_eq_self]
  have hFiniteConvolution : ∀ᵐ x ∂volume, squareFunction χ f x < ∞ := by
    filter_upwards [hSquare, hFinite] with x hx hfin
    exact hx ▸ hfin
  refine ⟨ae_all_iff.mpr (fun j => (hBlocks j).1), hMeas.aemeasurable.congr hSquare,
    hFiniteConvolution, hMemConvolution, ?_, ?_⟩
  · rw [hNorm, ← Lp.enorm_toLp hf]
    exact (mul_le_mul_left hInv _).trans (hLower (hf.toLp f))
  · rw [hNorm, ← Lp.enorm_toLp hf]
    exact hBound.trans (mul_le_mul_left (ENNReal.coe_le_coe.2 hBC) _)

end

end AN06.Fourier.HomogeneousLittlewoodPaley
