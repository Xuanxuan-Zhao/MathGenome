import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.Best
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.C01_HAAR_DEFINITION
import Mathlib.Topology.ContinuousMap.Compact

namespace Specs.JointExpansions.AN13

def nonHaarWitness : Prop :=
  ∀ {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (V : Submodule ℝ C(K, ℝ)) [FiniteDimensional ℝ V] {d : ℕ},
    1 ≤ d → ↑d ≤ (Set.univ : Set K).encard → Module.finrank ℝ V = d →
    ¬ _root_.JointExpansions.AN13.IsHaar V d →
    ∃ f h : C(K, ℝ), h ∈ V ∧ h ≠ 0 ∧ IsBest f (V : Set C(K, ℝ)) 0 ∧
      IsBest f (V : Set C(K, ℝ)) h ∧ ‖f‖ = 1 ∧ ‖f - h‖ = 1

end Specs.JointExpansions.AN13
