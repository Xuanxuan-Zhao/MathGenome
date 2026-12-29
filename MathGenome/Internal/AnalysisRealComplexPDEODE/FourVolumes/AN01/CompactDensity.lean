import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.D02_03
import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Batteries.Tactic.OpenPrivate

open Set MeasureTheory

namespace FourVolumes.AN01
open private positiveIntegral from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.SignedIntegral

private theorem integratePart {a b : ℝ} {g f : ℝ → ℝ}
    (hg : IntegrableOn g (Icc a b)) (hf : ContinuousOn f (Icc a b)) :
    let m := volume.restrict (Icc a b)
    let μ := m.withDensity (fun x => ENNReal.ofReal (g x))
    letI : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hg.2
    μ.toSignedMeasure.Integrable f ∧
    Integrable (fun x => max (g x) 0 * f x) m ∧
    (∫ᵛ x, f x ∂•μ.toSignedMeasure) = ∫ x, max (g x) 0 * f x ∂m := by
  intro m μ
  letI : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hg.2
  have hi : IntegrableOn (fun x => max (g x) 0) (Icc a b) := hg.integrable.pos_part
  have hp := hi.mul_continuousOn hf isCompact_Icc
  have hm := hg.integrable.aemeasurable.ennreal_ofReal
  have ht : ∀ᵐ x ∂m, ENNReal.ofReal (g x) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  refine ⟨?_, hp, ?_⟩
  · rw [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
    apply (integrable_withDensity_iff_integrable_smul₀' hm ht).2
    simpa only [ENNReal.toReal_ofReal', smul_eq_mul] using hp.integrable
  · rw [positiveIntegral, integral_withDensity_eq_integral_toReal_smul₀ hm ht]
    simp only [m, ENNReal.toReal_ofReal', smul_eq_mul]

theorem compactDensity :
  ∀ (F : ℝ → ℝ) (a b : ℝ), a < b → BV F a b → RightContinuousOn F a b →
    ∀ h : ℝ → ℝ, IntegrableOn h (Icc a b) →
    (∀ x ∈ Icc a b, F x = F a + ∫ t in a..x, h t) →
    let m := volume.restrict (Icc a b)
    dF F a b = m.withDensityᵥ h ∧
    (dF F a b).totalVariation = m.withDensity (fun x => ENNReal.ofReal |h x|) ∧
    ∀ f : ℝ → ℝ, ContinuousOn f (Icc a b) →
      (∫ᵛ x, f x ∂•(dF F a b)) = ∫ t in a..b, f t * h t := by
  intro F a b hab hF hc h hh hr m
  have hi : Integrable h m := hh
  have hv : SignedMeasure.totalVariation (m.withDensityᵥ h) =
      m.withDensity (fun x => ENNReal.ofReal |h x|) := by
    rw [totalVariation_eq_variation, Measure.variation_withDensityᵥ hi]
    simp only [← ofReal_norm, Real.norm_eq_abs]
  have he : dF F a b = m.withDensityᵥ h := by
    apply Eq.symm
    apply (compactStieltjes F a b hab hF hc).2.1
    refine ⟨?_, ?_, ?_⟩
    · unfold SupportedOnIcc
      rw [hv]
      apply withDensity_absolutelyContinuous
      simp [m, Measure.restrict_apply]
    · rw [withDensityᵥ_apply hi (measurableSet_singleton a)]
      simp [m]
    · intro u v hau huv hvb
      have hu := huv.le.trans hvb
      have hv' := hau.trans huv.le
      have h₁ : IntervalIntegrable h volume a u :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hau).2
          (hh.mono_set (Icc_subset_Icc le_rfl hu))
      have h₂ : IntervalIntegrable h volume u v :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le huv.le).2
          (hh.mono_set (Icc_subset_Icc hau hvb))
      have hs : Ioc u v ⊆ Icc a b := Ioc_subset_Icc_self.trans (Icc_subset_Icc hau hvb)
      rw [withDensityᵥ_apply hi measurableSet_Ioc, hr v ⟨hv', hvb⟩, hr u ⟨hau, hu⟩,
        ← intervalIntegral.integral_add_adjacent_intervals h₁ h₂,
        intervalIntegral.integral_of_le huv.le]
      unfold m
      rw [Measure.restrict_restrict_of_subset hs]
      abel
  refine ⟨he, by rw [he, hv], ?_⟩
  intro f hf
  obtain ⟨hp, ip, ep⟩ := integratePart hh hf
  obtain ⟨hn, ine, en⟩ := integratePart (g := fun x => -h x) hi.neg hf
  rw [he, withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part hi,
    VectorMeasure.integral_sub_vectorMeasure hp hn, ep, en, ← integral_sub ip ine,
    intervalIntegral.integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    dsimp only
    rw [← sub_mul, max_zero_sub_max_neg_zero_eq_self, mul_comm]

end FourVolumes.AN01
