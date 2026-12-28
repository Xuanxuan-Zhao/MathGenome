import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.Resolvent
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C01_01

open Filter Topology
open scoped ENNReal

namespace FourVolumeAnalysis.AN09

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

theorem resolventDifference (T : A) {z w : ℂ}
    (hz : z ∈ resolventSet ℂ T) (hw : w ∈ resolventSet ℂ T) :
    resolvent T z - resolvent T w = (w - z) • (resolvent T z * resolvent T w) := by
  calc
    _ = resolvent T z * ((algebraMap ℂ A w - T) - (algebraMap ℂ A z - T)) *
        resolvent T w := by
      rw [mul_sub, sub_mul, mul_assoc, (resolventLaws T w hw).1,
        (resolventLaws T z hz).2, mul_one, one_mul]
    _ = _ := by
      rw [sub_sub_sub_cancel_right, ← map_sub, Algebra.algebraMap_eq_smul_one,
        mul_smul_comm, mul_one, smul_mul_assoc]

theorem resolventSeries (T : A) (z : ℂ) (h : ‖T‖ < ‖z‖) :
    z ∈ resolventSet ℂ T ∧
    HasSum (fun n : ℕ => (z⁻¹) ^ (n + 1) • T ^ n) (resolvent T z) := by
  have hp := (norm_nonneg T).trans_lt h
  have hz := norm_pos_iff.mp hp
  have hs : ‖z⁻¹ • T‖ < 1 := by
    rw [norm_smul, norm_inv, inv_mul_lt_iff₀ hp, mul_one]
    exact h
  constructor
  · rw [spectrum.mem_resolventSet_iff]
    have he : algebraMap ℂ A z - T = algebraMap ℂ A z * (1 - z⁻¹ • T) := by
      rw [mul_sub, mul_one, Algebra.smul_def, ← mul_assoc, ← map_mul,
        mul_inv_cancel₀ hz, map_one, one_mul]
    rw [he]
    exact (hz.isUnit.map (algebraMap ℂ A)).mul (isUnit_one_sub_of_norm_lt_one hs)
  · have he : resolvent T z = z⁻¹ • resolvent (z⁻¹ • T) (1 : ℂ) := by
      lift z to ℂˣ using hz.isUnit
      simpa [Units.smul_def] using congr(z⁻¹ • $(spectrum.units_smul_resolvent_self
        (r := z) (a := T)))
    rw [he]
    simpa only [resolvent, map_one, smul_pow, smul_smul, pow_succ'] using
      (hasSum_geom_series_inverse _ hs).const_smul z⁻¹

theorem resolventAndSpectralRadius [Nontrivial A] (T : A) :
    Specs.FourVolumeAnalysis.AN09.resolventConclusions T := by
  have hn := spectrum.nonempty T
  have hc : IsCompact (spectrum ℂ T) := spectrum.isCompact T
  refine ⟨hn, hc, spectrum.isOpen_resolventSet T, fun _ hz =>
    (spectrum.hasDerivAt_resolvent_const_left hz).differentiableAt.differentiableWithinAt,
    ?_, (hc.image continuous_norm).isGreatest_sSup (hn.image _), ?_, resolventSeries T⟩
  · intro z hz w hw
    refine ⟨resolventDifference T hz hw, ?_⟩
    by_cases h : w = z
    · subst w
      exact Commute.refl _
    apply smul_right_injective A (sub_ne_zero.mpr h)
    dsimp only
    rw [← resolventDifference T hz hw, ← neg_sub z w, neg_smul,
      ← resolventDifference T hw hz, neg_sub]
  · obtain ⟨z, _, he⟩ := spectrum.exists_nnnorm_eq_spectralRadius T
    have hf : spectralRadius ℂ T ≠ ∞ := he ▸ ENNReal.coe_ne_top
    have ht := (ENNReal.tendsto_toReal hf).comp
      (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius T)
    rw [spectralRadiusToReal T hn] at ht
    simpa only [Function.comp_def, ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)]
      using! ht

theorem operatorResolventAndSpectralRadius {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] [Nontrivial X] (T : X →L[ℂ] X) :
    Specs.FourVolumeAnalysis.AN09.resolventConclusions T :=
  resolventAndSpectralRadius T

end FourVolumeAnalysis.AN09
