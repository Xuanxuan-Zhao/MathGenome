import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C04_11
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.IntegerBessel
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.BesovGagliardo
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.BesselSquare
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.Embeddings

noncomputable section
open MeasureTheory P102.Fractional
open scoped ENNReal
open P102.U2.CZLpData (Exponent)
open Specs.AN06.Fourier.Tempered (regularLp)
open Specs.FourierAN06.Scales
open Specs.FourierAN06.Scales.HigherDifference (EuclideanLp)
open Specs.JointAnalysis.AN11.Bessel (JValue)
open P102.Specs.U3 (Euclidean WeakTempered)

namespace JointAnalysis.AN11

private theorem potential_zero_dim (s : ℝ) (T : WeakTempered 0) : JValue s T = T := by
  have h : AN06.FunctionSpaces.besselSymbol (d := 0) s = fun _ => 1 := by
    funext x
    simp [Subsingleton.elim x 0, AN06.FunctionSpaces.besselSymbol,
      Specs.AN06.FunctionSpaces.besselSymbol]
  change TemperedDistribution.fourierMultiplierCLM ℂ
    (AN06.FunctionSpaces.besselSymbol s) T = T
  rw [h, TemperedDistribution.fourierMultiplierCLM_const, one_smul]
  rfl

private theorem seminorm_zero_dim (s : ℝ) (p : Exponent) (f : EuclideanLp 0 p.val) :
    seminorm Set.univ s p.val f = 0 := by
  have hp := ENNReal.toReal_pos (zero_lt_one.trans p.one_lt).ne' p.lt_top.ne
  simp only [seminorm, energy, ite_eq_left (Subsingleton.elim _ _), lintegral_zero,
    ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp)]

theorem weakDerivativesBessel : Specs.JointAnalysis.AN11.weakDerivativesBessel := by
  refine ⟨integerBessel, ?_⟩
  intro d s p hs hs'
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨1, 1, one_pos, ENNReal.one_lt_top, one_pos, ENNReal.one_lt_top, ?_, ?_⟩
    · intro _ f _
      exact ⟨f, (potential_zero_dim s _).symm, by simp [seminorm_zero_dim]⟩
    · intro _ T g hg
      rw [potential_zero_dim] at hg
      exact ⟨g, hg, by simp [seminorm_zero_dim], by simp [seminorm_zero_dim]⟩
  obtain ⟨r⟩ := (C06_01.resolutionsExist d).1
  obtain ⟨⟨A, B, hA, hAt, hB, hBt, hW⟩, hmem⟩ :=
    BesovGagliardo.equivalence hd r s p.val p.lt_top hs hs'
  obtain ⟨C, D, hC, hD, hH⟩ := BesselSquare.isomorphism r s p
  have comparison := FourierAN06.Scales.inhomogeneousEmbeddingBounds hd r s p.val 2
    p.one_lt.le p.lt_top (by norm_num)
  refine ⟨C * A, B * D, ENNReal.mul_pos (by exact_mod_cast hC.ne') hA.ne',
    ENNReal.mul_lt_top ENNReal.coe_lt_top hAt, ENNReal.mul_pos hB.ne' (by exact_mod_cast hD.ne'),
    ENNReal.mul_lt_top hBt ENNReal.coe_lt_top, ?_, ?_⟩
  · intro hp f hf
    have h := (comparison (regularLp f)).1
    rw [min_eq_left hp] at h
    have bound := h.trans (hW f).1
    obtain ⟨g, hg, _⟩ := (hH (regularLp f)).1.mp (bound.trans_lt
      (ENNReal.mul_lt_top hAt (ENNReal.add_lt_top.mpr ⟨enorm_lt_top, hf⟩)))
    refine ⟨g, hg, ?_⟩
    rw [mul_assoc]
    exact (((hH _).2 g).2 hg).1.trans (mul_le_mul' le_rfl bound)
  · intro hp T g hg
    have h := (comparison T).2
    rw [max_eq_left hp] at h
    have bound := h.trans (((hH T).2 g).2 hg).2
    obtain ⟨f, hf, hfin, _⟩ := (hmem T).mp (bound.trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top enorm_lt_top))
    refine ⟨f, hf, hfin, ?_⟩
    rw [← hf] at bound
    rw [mul_assoc]
    exact (hW f).2.trans (mul_le_mul' le_rfl bound)

end JointAnalysis.AN11
