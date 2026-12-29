import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.D01_06
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.VariationDefs

open Set MeasureTheory

namespace FourVolumes.AN01

theorem ac_regular :
  ∀ {F : ℝ → ℝ} {a b : ℝ}, a < b → AC F a b →
    UniformContinuousOn F (Icc a b) ∧ BV F a b := by
  intro F a b hab hF
  exact ⟨D11.Ch12.AcBasic.uniformContinuousOn hab.le hF, D11.Ch12.AcBasic.bv hab.le hF⟩

theorem ac_iff_primitive :
  ∀ {F : ℝ → ℝ} {a b : ℝ}, a < b →
    (AC F a b ↔ ∃ h : ℝ → ℝ, IntegrableOn h (Icc a b) ∧
      ∀ x ∈ Icc a b, F x = F a + ∫ t in a..x, h t) := by
  intro F a b hab
  exact (D11.Ch12.AcFtc.ftc_real F hab).1

theorem library_ac_iff_primitive :
  ∀ {F : ℝ → ℝ} {a b : ℝ}, a < b →
    (AbsolutelyContinuousOnInterval F a b ↔ ∃ h : ℝ → ℝ, IntegrableOn h (Icc a b) ∧
      ∀ x ∈ Icc a b, F x = F a + ∫ t in a..x, h t) := by
  intro F a b hab
  exact (ac_iff_library hab.le).symm.trans (ac_iff_primitive hab)

theorem hasDerivAt_of_representation :
  ∀ {F h : ℝ → ℝ} {a b : ℝ}, a < b → IntegrableOn h (Icc a b) →
    (∀ x ∈ Icc a b, F x = F a + ∫ t in a..x, h t) →
    ∀ᵐ x ∂volume.restrict (Icc a b), HasDerivAt F (h x) x := by
  intro F h a b hab hh hr
  rw [← restrict_Ioo_eq_restrict_Icc, ae_restrict_iff' measurableSet_Ioo]
  exact (D11.Ch12.AcFtc.representation_derivative F h hab hh hr).1

theorem variation_of_representation :
  ∀ {F h : ℝ → ℝ} {a b : ℝ}, a < b → IntegrableOn h (Icc a b) →
    (∀ x ∈ Icc a b, F x = F a + ∫ t in a..x, h t) →
    ∀ {u v : ℝ}, a ≤ u → u ≤ v → v ≤ b →
      variation F u v = ENNReal.ofReal (∫ t in u..v, |h t|) := by
  intro F h a b _hab hh hr u v hau huv hvb
  rcases huv.eq_or_lt with rfl | huv
  · simp
  have huvInt : IntegrableOn h (Icc u v) := hh.mono_set (Icc_subset_Icc hau hvb)
  have hauInt : IntervalIntegrable h volume a u :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hau).2
      (hh.mono_set (Icc_subset_Icc le_rfl (huv.le.trans hvb)))
  -- Rebase at u, keeping both endpoint values in the equality.
  have heq : EqOn F (fun x => F u + ∫ t in u..x, h t) (Icc u v) := by
    intro x hx
    have huxInt : IntervalIntegrable h volume u x :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hx.1).2
        (huvInt.mono_set (Icc_subset_Icc le_rfl hx.2))
    change F x = F u + ∫ t in u..x, h t
    rw [hr x ⟨hau.trans hx.1, hx.2.trans hvb⟩, hr u ⟨hau, huv.le.trans hvb⟩,
      add_assoc, intervalIntegral.integral_add_adjacent_intervals hauInt huxInt]
  refine (D11.Ch12.variation_congr heq).trans ?_
  have hv := D11.Ch12.AcPrimitive.primitive_variation h (F u) huv huvInt
  simp only [Real.norm_eq_abs] at hv
  exact hv

theorem ac_primitive :
  ∀ {h : ℝ → ℝ} {a b : ℝ} (c : ℝ), a < b → IntegrableOn h (Icc a b) →
    AC (fun x => c + ∫ t in a..x, h t) a b ∧
    ∀ᵐ x ∂volume.restrict (Icc a b), HasDerivAt (fun y => c + ∫ t in a..y, h t) (h x) x := by
  intro h a b c hab hh
  refine ⟨D11.Ch12.AcPrimitive.primitive_ac h c hab hh, ?_⟩
  rw [← restrict_Ioo_eq_restrict_Icc, ae_restrict_iff' measurableSet_Ioo]
  exact D11.Ch12.AcPrimitive.primitive_derivative h c hab hh

theorem ac_const_of_deriv_zero :
  ∀ {F : ℝ → ℝ} {a b : ℝ}, a < b → AC F a b →
    (∀ᵐ x ∂volume.restrict (Icc a b), deriv F x = 0) →
    ∀ x ∈ Icc a b, F x = F a := by
  intro F a b hab hF hz x hx
  have hr := ((D11.Ch12.AcFtc.ftc_real F hab).2.1.mp hF).2.2
  have hzero : (∫ t in a..x, deriv F t) = ∫ _t in a..x, (0 : ℝ) := by
    apply intervalIntegral.integral_congr_ae
    rw [uIoc_of_le hx.1]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hz] with t ht htx
    exact ht ⟨htx.1.le, htx.2.trans hx.2⟩
  rw [hr x hx, hzero]
  simp

end FourVolumes.AN01
