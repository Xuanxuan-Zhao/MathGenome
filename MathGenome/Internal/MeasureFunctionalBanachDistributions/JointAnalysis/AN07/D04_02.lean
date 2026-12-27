import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D04_02
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.TestOrder
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.CompactDual

namespace JointAnalysis.AN07

theorem localOrderAndCompactSupport : Expected.localOrderAndCompactSupport := by
  refine ⟨localOrder, compactDual, ?_⟩
  intro d 𝕜 inst Ω u hu
  obtain ⟨K, hK, R, hR, _⟩ := compactDual d 𝕜 Ω
  let v : K := ⟨u, (hK u).mpr hu⟩
  refine ⟨R.symm v, ?_, ?_⟩
  · intro φ
    rw [← hR, R.apply_symm_apply]
  · intro M hM
    apply R.injective
    rw [R.apply_symm_apply]
    apply Subtype.ext
    exact ContinuousLinearMap.ext fun φ => (hR M φ).trans (hM φ)

end JointAnalysis.AN07
