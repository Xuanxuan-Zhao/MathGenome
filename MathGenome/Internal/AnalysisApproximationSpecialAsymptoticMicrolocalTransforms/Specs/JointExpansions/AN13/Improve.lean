import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.Extrema

namespace JointExpansions.AN13.Expected

def uniformImprovement : Prop :=
  ∀ {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K] [Nonempty K]
    (e h : C(K, ℝ)), 0 < ‖e‖ → (∀ x ∈ activeSet e, 0 < e x * h x) →
    ∃ c τ : ℝ, 0 < c ∧ 0 < τ ∧ ∀ t : ℝ, 0 < t → t < τ →
      ‖e - t • h‖ ≤ ‖e‖ - c * t

end JointExpansions.AN13.Expected
