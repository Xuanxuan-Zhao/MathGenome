import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.C03_07
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.C03_05
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.C02_08
import Mathlib.Topology.Sequences

open Filter Topology
open scoped NNReal

namespace FourVolumes.AN01

theorem modulusExtensionToClosure : Specs.FourVolumes.AN01.modulusExtensionToClosure := by
  intro X K _ _ E f ω hω hzero hf
  have hu : UniformContinuous f := by
    apply Metric.uniformContinuous_iff.mpr
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp (hω.continuousAt (x := 0)) ε hε
    refine ⟨δ, hδ, ?_⟩
    intro x y hxy
    rw [dist_eq_norm]
    apply lt_of_le_of_lt (hf x y)
    have hz (t : ℝ≥0) : dist t 0 = (t : ℝ) := by
      rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero]
      exact abs_of_nonneg t.property
    rw [← hz, ← hzero] -- use continuity at zero
    exact h (by rw [hz, coe_nndist]; exact hxy)
  obtain ⟨F, _, hF, heq, hlim, huniq⟩ := scalarExtensionToClosure E f hu
  refine ⟨hu, F, hF, heq, ?_, huniq⟩
  intro x y
  obtain ⟨u, huE, hux⟩ := mem_closure_iff_seq_limit.mp x.property
  obtain ⟨v, hvE, hvy⟩ := mem_closure_iff_seq_limit.mp y.property
  let a : ℕ → E := fun n => ⟨u n, huE n⟩
  let b : ℕ → E := fun n => ⟨v n, hvE n⟩
  have hl := ((hlim x a hux).sub (hlim y b hvy)).norm
  have hr := ((NNReal.continuous_coe.comp hω).tendsto _).comp (hux.nndist hvy)
  exact realSequenceLimitOrder _ _ _ _ hl hr (Eventually.of_forall fun n => hf (a n) (b n))

theorem holderExtensionToClosure : Specs.FourVolumes.AN01.holderExtensionToClosure := by
  intro X K _ _ E f C α hC hα _ hf
  let c : ℝ≥0 := ⟨C, hC⟩
  let ω : ℝ≥0 → ℝ≥0 := fun t => c * t ^ α
  have hω : Continuous ω := (continuous_const (y := c)).mul (NNReal.continuous_rpow_const hα.le)
  have hz : ω 0 = 0 := by simp [ω, NNReal.zero_rpow hα.ne']
  exact modulusExtensionToClosure E f ω hω hz hf

theorem lipschitzExtensionToClosure : Specs.FourVolumes.AN01.lipschitzExtensionToClosure := by
  intro X K _ _ E f C hC hf
  simpa only [Real.rpow_one] using
    holderExtensionToClosure E f C 1 hC zero_lt_one le_rfl (by simpa only [Real.rpow_one] using hf)

end FourVolumes.AN01
