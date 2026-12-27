import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.NormalizedKernel
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.C04_05

open MeasureTheory ProbabilityTheory
open scoped ENNReal
universe u v

namespace JointAnalysis.AN03.NormalizedKernel

theorem exists_kernel : Specs.JointAnalysis.AN03.NormalizedKernel.exists_kernel.{u,v} := by
  intro S T m n α β hα hβ t₀ p hp
  let r := fun s : S => ∫⁻ t, p (s,t) ∂β
  have hr : Measurable r := hp.lintegral_prod_right'
  let F := fun s : S => if 0 < r s ∧ r s < ∞ then
    (r s)⁻¹ • β.withDensity (fun t => p (s,t)) else Measure.dirac t₀
  have evalF (s : S) (B : Set T) (hB : MeasurableSet B) :
      F s B = if 0 < r s ∧ r s < ∞ then
        (r s)⁻¹ * ∫⁻ t in B, p (s,t) ∂β else B.indicator (fun _ => 1) t₀ := by
    unfold F
    split
    · rw [Measure.smul_apply, withDensity_apply _ hB, smul_eq_mul]
    · exact Measure.dirac_apply' _ hB
  have prob (s : S) : IsProbabilityMeasure (F s) := by
    constructor
    rw [evalF s _ MeasurableSet.univ, Measure.restrict_univ]
    split
    · next h => exact ENNReal.inv_mul_cancel h.1.ne' h.2.ne
    · simp
  have meas (B : Set T) (hB : MeasurableSet B) : Measurable (fun s => F s B) := by
    have hn : Measurable (fun s : S => ∫⁻ t in B, p (s,t) ∂β) :=
      hp.lintegral_prod_right' (ν := β.restrict B)
    simp only [evalF _ B hB]
    exact Measurable.ite ((measurableSet_lt measurable_const hr).inter
      (measurableSet_lt hr measurable_const)) (hr.inv.mul hn) measurable_const
  obtain ⟨K, hK, hF⟩ := (C04_05.family_iff F).mp ⟨prob, meas⟩
  refine ⟨hr, K, hK, hF, ?_⟩
  intro s B hB
  rw [hF]
  exact evalF s B hB

end JointAnalysis.AN03.NormalizedKernel
