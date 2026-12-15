import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MEntropy
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

open MeasureTheory
open scoped ENNReal

namespace Geo05

variable {X : Type*} [MeasurableSpace X]

private theorem withDensity_entropyDensity_eq_rnDeriv (μ m : Measure X)
    [IsFiniteMeasure μ] :
    m.withDensity (fun x ↦ ENNReal.ofReal (entropyDensity μ m x)) =
      m.withDensity (μ.rnDeriv m) :=
  withDensity_congr_ae (ofReal_toReal_ae_eq (μ.rnDeriv_lt_top m))

theorem entropyDensity_decomposition (μ m : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure m] :
    μ = m.withDensity (fun x ↦ ENNReal.ofReal (entropyDensity μ m x)) +
      entropySingularPart μ m := by
  rw [withDensity_entropyDensity_eq_rnDeriv, add_comm]
  exact μ.haveLebesgueDecomposition_add m

theorem entropySingularPart_carrier (μ m : Measure X) :
    ∃ A : Set X, MeasurableSet A ∧ m A = 0 ∧ entropySingularPart μ m Aᶜ = 0 :=
  (μ.mutuallySingular_singularPart m).symm

theorem integrable_entropyDensity (μ m : Measure X) [IsFiniteMeasure μ] :
    Integrable (entropyDensity μ m) m :=
  integrable_toReal_of_lintegral_ne_top (μ.measurable_rnDeriv m).aemeasurable
    (μ.lintegral_rnDeriv_lt_top m).ne

theorem integral_entropyDensity_le_one (μ m : Measure X) [IsProbabilityMeasure μ] :
    (∫ x, entropyDensity μ m x ∂m) ≤ 1 := by
  simpa [entropyDensity, Specs.Geo05.entropyDensity, measureReal_def] using
    (Measure.setIntegral_toReal_rnDeriv_le (μ := μ) (ν := m)
      (s := Set.univ) (measure_ne_top μ Set.univ))

theorem integrable_entropyDensity_rpow (μ m : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure m] (p : ℝ) (hp : 0 < p) (hp₁ : p < 1) :
    Integrable (fun x ↦ entropyDensity μ m x ^ p) m := by
  have hρ := integrable_entropyDensity μ m
  have hnorm : Integrable (fun x ↦ ‖entropyDensity μ m x‖ ^ (1 : ℝ)) m := by
    simpa only [Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg (entropyDensity_nonneg μ m _)]
      using hρ
  simpa only [Real.norm_eq_abs, abs_of_nonneg (entropyDensity_nonneg μ m _)] using
    integrable_norm_rpow_of_le hρ.aestronglyMeasurable hp.le zero_le_one hp₁.le hnorm

theorem withDensity_entropyDensity_eq (μ m : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure m] (hμm : μ ≪ m) :
    m.withDensity (fun x ↦ ENNReal.ofReal (entropyDensity μ m x)) = μ := by
  rw [withDensity_entropyDensity_eq_rnDeriv, μ.withDensity_rnDeriv_eq m hμm]

theorem entropyDensity_pos_ae (μ m : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure m] (hμm : μ ≪ m) :
    ∀ᵐ x ∂μ, 0 < entropyDensity μ m x ∧ μ.rnDeriv m x < ∞ := by
  filter_upwards [Measure.rnDeriv_pos hμm, hμm.ae_le (μ.rnDeriv_lt_top m)] with x hx hxfin
  exact ⟨ENNReal.toReal_pos hx.ne' hxfin.ne, hxfin⟩

theorem integral_entropyDensity_rpow_sub_one (μ m : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure m] (hμm : μ ≪ m)
    (p : ℝ) (hp : 0 < p) (hp₁ : p < 1) :
    Integrable (fun x ↦ entropyDensity μ m x ^ (p - 1)) μ ∧
      (∫ x, entropyDensity μ m x ^ (p - 1) ∂μ) = ∫ x, entropyDensity μ m x ^ p ∂m := by
  -- The weighted identity is needed on the reference measure, where zero density is allowed.
  have hmul (x : X) :
      entropyDensity μ m x * entropyDensity μ m x ^ (p - 1) = entropyDensity μ m x ^ p := by
    by_cases hx : entropyDensity μ m x = 0
    · simp [hx, Real.zero_rpow hp.ne']
    · rw [Real.rpow_sub_one hx, mul_comm, div_mul_cancel₀ _ hx]
  refine ⟨?_, ?_⟩
  · apply (integrable_toReal_rnDeriv_mul_iff hμm).mp
    exact (integrable_entropyDensity_rpow μ m p hp hp₁).congr
      (Filter.Eventually.of_forall fun x ↦ (hmul x).symm)
  · exact (integral_toReal_rnDeriv_mul hμm).symm.trans
      (integral_congr_ae (Filter.Eventually.of_forall hmul))

theorem integral_entropyDensity_rpow_sub_one_congr (μ m : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure m] (hμm : μ ≪ m)
    (p : ℝ) (hp : 0 < p) (hp₁ : p < 1) {f : X → ℝ}
    (hf : f =ᵐ[μ] (fun x ↦ entropyDensity μ m x ^ (p - 1))) :
    Integrable f μ ∧ (∫ x, f x ∂μ) = ∫ x, entropyDensity μ m x ^ p ∂m := by
  obtain ⟨hi, heq⟩ := integral_entropyDensity_rpow_sub_one μ m hμm p hp hp₁
  exact ⟨hi.congr hf.symm, (integral_congr_ae hf).trans heq⟩

end Geo05
