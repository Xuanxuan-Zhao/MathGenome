import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MRadon
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory
open scoped ENNReal

namespace Geo05

/-- A probability carried by `A` has power entropy at most `m.real A ^ (1 / N')`. -/
theorem powerEntropy_le_measureReal_rpow_of_carried {X : Type*} [MeasurableSpace X]
    (μ m : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure m]
    (A : Set X) (hA : MeasurableSet A) (hμA : μ Aᶜ = 0) (N' : ℝ) (hN : 1 < N') :
    powerEntropy (1 - 1 / N') μ m ≤ (m.real A) ^ (1 / N') := by
  let p : ℝ := 1 - 1 / N'
  let ρ := entropyDensity μ m
  have hNpos : 0 < N' := zero_lt_one.trans hN
  have hp : 0 < p := sub_pos.mpr ((div_lt_one hNpos).2 hN)
  have hp₁ : p < 1 := sub_lt_self _ (one_div_pos.mpr hNpos)
  have hρ (x : X) : 0 ≤ ρ x := entropyDensity_nonneg μ m x
  have hi : Integrable ρ m := integrable_entropyDensity μ m
  -- The absolutely continuous part has zero mass outside the carrier.
  have hρc : ρ =ᵐ[m.restrict Aᶜ] 0 := by
    apply (integral_eq_zero_iff_of_nonneg hρ hi.restrict).mp
    have hle : (∫ x in Aᶜ, ρ x ∂m) ≤ μ.real Aᶜ :=
      Measure.setIntegral_toReal_rnDeriv_le (measure_ne_top μ Aᶜ)
    rw [measureReal_def, hμA, ENNReal.toReal_zero] at hle
    exact le_antisymm hle (integral_nonneg hρ)
  have hpowc : (∫ x in Aᶜ, ρ x ^ p ∂m) = 0 := by
    calc
      (∫ x in Aᶜ, ρ x ^ p ∂m) = ∫ _ in Aᶜ, (0 : ℝ) ∂m := by
        apply integral_congr_ae
        filter_upwards [hρc] with x hx
        change ρ x = 0 at hx
        rw [hx, Real.zero_rpow hp.ne']
      _ = 0 := integral_zero _ _

  have hconj : (p⁻¹).HolderConjugate N' := by
    refine ⟨?_, inv_pos.mpr hp, hNpos⟩
    simp [p, one_div]
  have hpow (x : X) : (ρ x ^ p) ^ p⁻¹ = ρ x := by
    rw [← Real.rpow_mul (hρ x), mul_inv_cancel₀ hp.ne', Real.rpow_one]
  have hLp : MemLp (fun x ↦ ρ x ^ p) (ENNReal.ofReal p⁻¹) (m.restrict A) := by
    have hm : AEStronglyMeasurable (fun x ↦ ρ x ^ p) (m.restrict A) :=
      ((entropyDensity_measurable μ m).pow_const p).aestronglyMeasurable
    refine (integrable_norm_rpow_iff hm (by simp [hp]) ENNReal.ofReal_ne_top).mp ?_
    simp only [ENNReal.toReal_ofReal (inv_nonneg.mpr hp.le), Real.norm_of_nonneg
      (Real.rpow_nonneg (hρ _) _), hpow]
    exact hi.restrict
  have hHolder := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := m.restrict A) hconj
    (ae_of_all _ fun x ↦ Real.rpow_nonneg (hρ x) p)
    (ae_of_all _ fun _ ↦ (zero_le_one : (0 : ℝ) ≤ 1))
    hLp (memLp_const (1 : ℝ))
  have hmass : (∫ x in A, ρ x ∂m) ≤ 1 :=
    (setIntegral_le_integral hi (ae_of_all _ hρ)).trans (integral_entropyDensity_le_one μ m)
  calc
    powerEntropy (1 - 1 / N') μ m = ∫ x in A, ρ x ^ p ∂m := by
      change (∫ x, ρ x ^ p ∂m) = _
      rw [← integral_add_compl hA (integrable_entropyDensity_rpow μ m p hp hp₁), hpowc, add_zero]
    _ ≤ (∫ x in A, ρ x ∂m) ^ p * (m.real A) ^ (1 / N') := by
      simpa [hpow, one_div, integral_const, Measure.restrict_apply_univ] using hHolder
    _ ≤ (m.real A) ^ (1 / N') := by
      have hmasspow := Real.rpow_le_rpow (integral_nonneg hρ) hmass hp.le
      rw [Real.one_rpow] at hmasspow
      exact mul_le_of_le_one_left (Real.rpow_nonneg ENNReal.toReal_nonneg _) hmasspow

end Geo05
