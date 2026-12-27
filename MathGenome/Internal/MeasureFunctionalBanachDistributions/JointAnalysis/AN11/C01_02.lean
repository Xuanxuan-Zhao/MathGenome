import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C01_02
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.D04_02

namespace JointAnalysis.AN11

/-- The complex case of AN07-D04-02 on the shared Euclidean test space. -/
theorem localOrderAndCompactDuals : Expected.localOrderAndCompactDuals := by
  intro d U
  obtain ⟨order, dual, _⟩ := AN07.localOrderAndCompactSupport
  obtain ⟨D, hD, R, hR, cutoff⟩ := dual d ℂ U
  exact ⟨order d ℂ U, D, hD, R, hR, R.symm_apply_apply,
    fun u => ⟨R.apply_symm_apply u, cutoff u⟩⟩

end JointAnalysis.AN11
