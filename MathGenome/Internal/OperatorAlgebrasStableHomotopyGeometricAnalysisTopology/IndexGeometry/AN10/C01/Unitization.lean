import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C01.Unitization
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.BanachAlgebra.NeumannResolvent
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.BanachAlgebra.UnitizationQuotient

namespace IndexGeometry.AN10.C01
open ExpandedFA.BanachAlgebra
universe u

theorem unitization_conditional : Specs.IndexGeometry.AN10.C01.unitization.{u} :=
  ⟨UnitizationQuotient.unitization_formulas, UnitizationQuotient.unitization_banach⟩

theorem neumannSeries_conditional : Specs.IndexGeometry.AN10.C01.neumannSeries.{u} := by
  intro A _ _ hA c hc
  obtain ⟨hs, hr, hl⟩ := algebra_neumann_series A hA c hc
  have hu : IsUnit (1 - c) := ⟨⟨_, _, hr, hl⟩, rfl⟩
  refine ⟨hu, ?_⟩
  rw [← Ring.inverse_mul_cancel_left _ (∑' n : ℕ, c ^ n) hu, hr, mul_one] at hs
  exact hs

theorem inversion_conditional : Specs.IndexGeometry.AN10.C01.inversion.{u} := by
  intro A _ _ hA
  let : CompleteSpace A := hA.1
  refine ⟨algebra_invertibles_open A hA, ?_⟩
  intro x hx
  obtain ⟨u, rfl⟩ := (show IsUnit x from hx)
  exact (NormedRing.inverse_continuousAt u).continuousWithinAt

theorem resolventIdentity_conditional : Specs.IndexGeometry.AN10.C01.resolventIdentity.{u} := by
  intro A _ _ hA a z w hz hw
  exact algebra_resolvent_identity A hA a z w (not_not.mp hz) (not_not.mp hw)

theorem resolventAnalytic_conditional : Specs.IndexGeometry.AN10.C01.resolventAnalytic.{u} := by
  intro A _ _ hA a z hz
  exact algebra_resolvent_analytic A hA a z (not_not.mp hz)

theorem resolventBound_conditional : Specs.IndexGeometry.AN10.C01.resolventBound.{u} := by
  intro A _ _ hA a z hz
  let : NormOneClass A := hA.2.2
  obtain ⟨hu, hs⟩ := algebra_resolvent_exterior_series A hA a z hz
  refine ⟨fun h => h hu, ?_⟩
  have hp := (norm_nonneg a).trans_lt hz
  have hq : ‖a‖ / ‖z‖ < 1 := (div_lt_one hp).mpr hz
  have hg := (hasSum_geometric_of_lt_one (div_nonneg (norm_nonneg a) hp.le) hq).mul_left ‖z‖⁻¹
  have he : ‖z‖⁻¹ * (1 - ‖a‖ / ‖z‖)⁻¹ = (‖z‖ - ‖a‖)⁻¹ := by
    rw [← mul_inv, mul_sub, mul_one, mul_div_cancel₀ _ hp.ne']
  rw [← he]
  apply hs.norm_le_of_bounded hg
  intro n
  rw [norm_smul, norm_inv, norm_pow, pow_succ, div_pow, div_eq_mul_inv, mul_inv_rev]
  calc
    _ ≤ (‖z‖⁻¹ * (‖z‖ ^ n)⁻¹) * ‖a‖ ^ n :=
      mul_le_mul_of_nonneg_left (norm_pow_le a n) (by positivity)
    _ = _ := by ac_rfl

end IndexGeometry.AN10.C01

universe v8_closure_cccdc925ead9b43f_u0
theorem _root_.«IndexGeometry».«AN10».«C01».«inversion» : _root_.«Specs».«IndexGeometry».«AN10».«C01».«inversion».{v8_closure_cccdc925ead9b43f_u0} :=
  @_root_.«IndexGeometry».«AN10».«C01».«inversion_conditional».{v8_closure_cccdc925ead9b43f_u0}
theorem _root_.«IndexGeometry».«AN10».«C01».«neumannSeries» : _root_.«Specs».«IndexGeometry».«AN10».«C01».«neumannSeries».{v8_closure_cccdc925ead9b43f_u0} :=
  @_root_.«IndexGeometry».«AN10».«C01».«neumannSeries_conditional».{v8_closure_cccdc925ead9b43f_u0}
theorem _root_.«IndexGeometry».«AN10».«C01».«resolventAnalytic» : _root_.«Specs».«IndexGeometry».«AN10».«C01».«resolventAnalytic».{v8_closure_cccdc925ead9b43f_u0} :=
  @_root_.«IndexGeometry».«AN10».«C01».«resolventAnalytic_conditional».{v8_closure_cccdc925ead9b43f_u0}
theorem _root_.«IndexGeometry».«AN10».«C01».«resolventBound» : _root_.«Specs».«IndexGeometry».«AN10».«C01».«resolventBound».{v8_closure_cccdc925ead9b43f_u0} :=
  @_root_.«IndexGeometry».«AN10».«C01».«resolventBound_conditional».{v8_closure_cccdc925ead9b43f_u0}
theorem _root_.«IndexGeometry».«AN10».«C01».«resolventIdentity» : _root_.«Specs».«IndexGeometry».«AN10».«C01».«resolventIdentity».{v8_closure_cccdc925ead9b43f_u0} :=
  @_root_.«IndexGeometry».«AN10».«C01».«resolventIdentity_conditional».{v8_closure_cccdc925ead9b43f_u0}
theorem _root_.«IndexGeometry».«AN10».«C01».«unitization» : _root_.«Specs».«IndexGeometry».«AN10».«C01».«unitization».{v8_closure_cccdc925ead9b43f_u0} :=
  @_root_.«IndexGeometry».«AN10».«C01».«unitization_conditional».{v8_closure_cccdc925ead9b43f_u0}
