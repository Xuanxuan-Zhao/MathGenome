import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.Beurling
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.FourierWeak
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.MultiplierNorm

open MeasureTheory Complex
open scoped ComplexConjugate

namespace FourVolumeAnalysis.AN04

private lemma pair_zero_l2 (φ : ℂ → ℂ) :
    planePairing Set.univ (0 : PlaneL2) φ = 0 := by
  unfold planePairing
  rw [setIntegral_univ]
  refine (integral_congr_ae ?_).trans (integral_zero ℂ ℂ)
  filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℂ)] with z hz
  simp only [hz, Pi.zero_apply, zero_mul]

private lemma pair_neg_l2 (f : PlaneL2) (φ : ℂ → ℂ) :
    planePairing Set.univ (-f : PlaneL2) φ = -planePairing Set.univ f φ := by
  unfold planePairing
  rw [setIntegral_univ, setIntegral_univ, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_neg f] with z hz
  simp only [hz, Pi.neg_apply, neg_mul]

private lemma dbar_symbol (ξ : ℂ) : I * ξ.re - ξ.im = I * ξ := by
  apply Complex.ext <;> simp

private lemma wirtinger_symbol (ξ : ℂ) : I * ξ.re + ξ.im = I * conj ξ := by
  apply Complex.ext <;> simp

theorem dbar_beurling (h : PlaneL2) (φ : ℂ → ℂ) (hφ : IsPlaneTest Set.univ φ) :
    planePairing Set.univ (beurling h) (dbar φ) = planePairing Set.univ h (wirtinger φ) := by
  have H := (FourierWeak.fourierWeak 0 0 (-h) (beurling h) 0).mpr
  apply Eq.symm
  apply sub_eq_zero.mp
  suffices A : ∀ ψ, IsPlaneTest Set.univ ψ →
      planePairing Set.univ h (wirtinger ψ) - planePairing Set.univ (beurling h) (dbar ψ) = 0 from
    A φ hφ
  simp only [pair_zero_l2, pair_neg_l2, neg_zero, sub_zero, sub_neg_eq_add, zero_add] at H
  apply H
  rw [map_zero, map_neg]
  filter_upwards [planeFourier_beurling h, Lp.coeFn_neg (planeFourier h),
    Lp.coeFn_zero ℂ 2 (volume : Measure ℂ), volume.ae_ne (0 : ℂ)] with ξ hb hn hz hξ
  simp only [hb, hn, hz, Pi.zero_apply, Pi.neg_apply, beurlingSymbol, ite_eq_right hξ,
    dbar_symbol, wirtinger_symbol, mul_zero, zero_add]
  field_simp
  ring

theorem eq_zero_of_dbar_eq_zero (g : PlaneL2) (hg : ∀ φ, IsPlaneTest Set.univ φ →
    planePairing Set.univ g (dbar φ) = 0) : g = 0 := by
  have H := (FourierWeak.fourierWeak 0 0 0 g 0).mp (by
    intro φ hφ
    simp only [neg_zero, sub_zero, pair_zero_l2, hg φ hφ])
  apply planeFourier.injective
  rw [map_zero] at H ⊢
  apply Lp.ext
  filter_upwards [H, Lp.coeFn_zero ℂ 2 (volume : Measure ℂ),
    volume.ae_ne (0 : ℂ)] with ξ he hz hξ
  simp only [hz, Pi.zero_apply, mul_zero, zero_add, dbar_symbol] at he ⊢
  exact (mul_eq_zero.mp he).resolve_left
    (mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) (mul_ne_zero I_ne_zero hξ))

end FourVolumeAnalysis.AN04
