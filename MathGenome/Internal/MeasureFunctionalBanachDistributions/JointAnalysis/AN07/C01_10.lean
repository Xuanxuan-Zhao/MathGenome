import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.C01_10
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.C02HilbertSum
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.C02HilbertSumComplete

namespace JointAnalysis.AN07.C01_10

open ExpandedFA.P1

theorem hilbert_sum : Spec.HilbertSum := by
  intro I H 𝕜 _ _ _ _
  obtain ⟨hc, hp, _, hd, hs⟩ :=
    C02HilbertSumComplete.completeness_and_density H (𝕜 := 𝕜)
  refine ⟨C02HilbertSum.memℓp_iff_squareSummable,
    C02HilbertSum.norm_sq_eq_sup, C02HilbertSum.hasSum_inner (𝕜 := 𝕜),
    hc, hd, hs, fun i => (hp i).2, ?_⟩
  intro i
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm_sub, dist_eq_norm_sub, ← map_sub]
  exact C02HilbertSum.norm_inclusion (𝕜 := 𝕜) i (x - y)

end JointAnalysis.AN07.C01_10
