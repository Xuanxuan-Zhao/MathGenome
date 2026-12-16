import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ArithDefs

open Filter
open scoped Topology

namespace ShiftLimits.Questions.MoebiusDensitySpec

/-- The fraction of positive integers at most (N) with nonzero Möbius value
tends to (6/\pi^2). -/
def moebiusDensityStatement : Prop := by
  classical
  exact Tendsto
    (fun N : ℕ => OrdinaryV89.prefixAverage (N : ℝ)
      (fun n => if OrdinaryV89.moebius n ≠ 0 then 1 else 0))
    atTop (𝓝 ((6 / Real.pi ^ 2 : ℝ) : ℂ))

end ShiftLimits.Questions.MoebiusDensitySpec
