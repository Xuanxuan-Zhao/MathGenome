import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.C04_07
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.NormalizedKernel
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.NonnegativeChange
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

open MeasureTheory ProbabilityTheory
open scoped ENNReal
universe u v

namespace JointAnalysis.AN03.C04_07

theorem joint_density_kernel : Specs.JointAnalysis.AN03.C04_07.joint_density_kernel.{u,v} := by
  intro S T m n α β hα hβ M hM p hp hd t₀
  let r := fun s : S => ∫⁻ t, p (s,t) ∂β
  let μ := M.map Prod.fst
  obtain ⟨hr, K, hK, _, evalK⟩ := NormalizedKernel.exists_kernel α β t₀ p hp
  have rect (A : Set S) (B : Set T) (hA : MeasurableSet A) (hB : MeasurableSet B) :
      M (A ×ˢ B) = ∫⁻ s in A, ∫⁻ t in B, p (s,t) ∂β ∂α := by
    rw [hd _ (hA.prod hB), setLIntegral_prod p hp.aemeasurable]
  have marginal : μ = α.withDensity r := by
    apply NonnegativeChange.eq_withDensity α μ r hr
    intro A hA
    have pre : Prod.fst ⁻¹' A = A ×ˢ (Set.univ : Set T) := by
      ext
      simp
    rw [show μ = M.map Prod.fst from rfl, Measure.map_apply measurable_fst hA,
      pre, rect A _ hA MeasurableSet.univ, Measure.restrict_univ]
  have mass : (∫⁻ s, r s ∂α) = 1 := by
    rw [← Measure.restrict_univ (μ := α), ← withDensity_apply r MeasurableSet.univ,
      ← marginal, show μ = M.map Prod.fst from rfl,
      Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ, measure_univ]
  have fin : ∀ᵐ s ∂α, r s < ∞ := ae_lt_top hr (mass ▸ ENNReal.one_ne_top)
  have good : ∀ᵐ s ∂μ, 0 < r s ∧ r s < ∞ := by
    rw [marginal, ae_withDensity_iff hr]
    exact fin.mono fun _ hs hn => ⟨pos_of_ne_zero hn, hs⟩
  refine ⟨hr, marginal, mass, fin, good, K, hK, evalK, ?_⟩
  change M = μ.compProd K
  apply Measure.ext_prod
  intro A B hA hB
  rw [rect A B hA hB, Measure.compProd_apply_prod hA hB, marginal,
    restrict_withDensity hA, lintegral_withDensity_eq_lintegral_mul _ hr (K.measurable_coe hB)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae fin] with s hs
  change (∫⁻ t in B, p (s,t) ∂β) = r s * K s B
  by_cases hz : r s = 0
  · rw [hz, zero_mul]
    exact le_zero_iff.mp ((setLIntegral_le_lintegral B (fun t => p (s,t))).trans hz.le)
  · rw [evalK s B hB, ite_eq_left (show 0 < r s ∧ r s < ∞ from ⟨pos_of_ne_zero hz, hs⟩),
      ← mul_assoc, mul_comm (r s), ENNReal.inv_mul_cancel hz hs.ne, one_mul]

end JointAnalysis.AN03.C04_07
