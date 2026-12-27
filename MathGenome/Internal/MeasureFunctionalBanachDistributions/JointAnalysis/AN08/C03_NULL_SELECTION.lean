import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C03_NULL_SELECTION
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.BasicSelection

open Filter Topology ExpandedFA.P1
namespace JointAnalysis.AN08.Selection

theorem normalized : Spec.normalized :=
  BasicSelection.normalized_basic_sequence

theorem weaklyNull : Spec.weaklyNull := by
  intro 𝕜 E _ _ _ _ s hs hlower
  obtain ⟨φ, hφ, a, ha, hbound⟩ := hlower
  refine BasicSelection.weakly_null_basic_subsequence s hs ?_
  intro hzero
  have hsub := hzero.comp hφ.tendsto_atTop
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp hsub a ha).exists
  exact (hbound n).not_gt (by simpa only [Function.comp_apply, dist_zero_right] using hn)

end JointAnalysis.AN08.Selection
