import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.C06_03
import MathGenome.Internal.RealAnalysis.D11.Ch20.LinfinityDualBoundary

open MeasureTheory
open scoped ENNReal BoundedContinuousFunction

namespace JointAnalysis.AN03.C06_03

theorem bounded_sequences : Specs.JointAnalysis.AN03.C06_03.bounded_sequences := by
  intro K _ a
  constructor
  · rintro ⟨C, h⟩
    exact ⟨BoundedContinuousFunction.ofNormedAddCommGroupDiscrete a C h, fun _ => rfl⟩
  · rintro ⟨b, hb⟩
    exact ⟨‖b‖, fun n => by rw [← hb n]; exact b.norm_coe_le_norm n⟩

theorem summable_sequences : Specs.JointAnalysis.AN03.C06_03.summable_sequences := by
  intro K _ g
  constructor
  · intro h
    have hg : MemLp g 1 Measure.count :=
      memLp_one_iff_integrable.mpr (integrable_count_iff.mpr h)
    exact ⟨hg.toLp g, Measure.ae_count_iff.mp (MemLp.coeFn_toLp hg)⟩
  · rintro ⟨G, hG⟩
    rw [← show (⇑G) = g from funext hG]
    exact integrable_count_iff.mp (memLp_one_iff_integrable.mp (Lp.memLp G))

theorem reverse_endpoint : Specs.JointAnalysis.AN03.C06_03.reverse_endpoint := by
  intro K _ _ _
  obtain ⟨E, hE, L, hnorm, hone, hunit, hre, him, hpair⟩ :=
    D11.Ch20.LinfinityDualBoundary.counting_dual_boundary K
  let Λ := L.comp (E : (ℕ →ᵇ K) →L[K] Lp K ∞ (Measure.count : Measure ℕ))
  refine ⟨E, hE, Λ, ?_, hone, hunit, ?_, ?_, ?_⟩
  · exact (ContinuousLinearMap.opNorm_comp_linearIsometryEquiv L E).trans hnorm
  · intro a ha
    apply hre (E a)
    simpa only [hE] using ha
  · intro a ha
    apply him (E a)
    simpa only [hE] using ha
  · intro g hg
    obtain ⟨G, hG⟩ := (summable_sequences K g).mp hg
    obtain ⟨hint, hno⟩ := hpair G
    constructor
    · intro a
      simpa only [hE, hG] using integrable_count_iff.mp (hint (E a))
    · intro h
      apply hno
      intro f
      obtain ⟨a, rfl⟩ := E.surjective f
      rw [integral_countable (hint (E a))]
      change Λ a = _
      rw [h a]
      simp [hE, hG]

end JointAnalysis.AN03.C06_03
