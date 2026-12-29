import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.Periodic

namespace Specs.JointExpansions.AN13.Periodic

def oddGridBoundType : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (t : Circle),
    let m := 2 * n + 1
    (∑ j ∈ Finset.range m,
      ‖dirichletKernel n (t - ((2 * Real.pi * j / m : ℝ) : Circle))‖) / (m : ℝ)
      ≤ C * (1 + Real.log (n + 1))

end Specs.JointExpansions.AN13.Periodic
