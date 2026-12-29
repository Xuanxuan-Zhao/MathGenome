import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.WeightedModulus

namespace JointExpansions.AN13.Expected

def ditzianInverse : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∃ D : ℝ, 0 < D ∧
    ∀ {𝕂 : Type*} [RCLike 𝕂] (f : C(SymmInterval, 𝕂)) (n : ℕ), 1 ≤ n →
      weightedModulus r f (1 / (n : ℝ)) ≤ D * (1 / (n : ℝ)) ^ r *
        ∑ k ∈ Finset.range (n + 1), ((k : ℝ) + 1) ^ (r - 1) *
          Metric.infDist f (intervalPoly 𝕂 (-1) 1 k : Set C(SymmInterval, 𝕂))

end JointExpansions.AN13.Expected
