import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.C01_03
import MathGenome.SingleVariableAnalysis.Sequences

open Filter Set SingleVariableAnalysis
open scoped Topology

namespace FourVolumes.AN01

/-- AN01-C01-03. Shrinking lengths are needed only for uniqueness. -/
theorem nestedIntervalPrinciple (a b : ℕ → ℝ)
    (hne : ∀ n, (Icc (a n) (b n)).Nonempty)
    (hnest : ∀ n, Icc (a (n + 1)) (b (n + 1)) ⊆ Icc (a n) (b n)) :
    (⋂ n, Icc (a n) (b n)).Nonempty ∧
      (Tendsto (fun n => b n - a n) atTop (𝓝 0) →
        ∃ x : ℝ, (⋂ n, Icc (a n) (b n)) = {x}) := by
  have hab : ∀ n, a n ≤ b n := fun n => nonempty_Icc.mp (hne n)
  refine ⟨nested_intervals_nonempty a b hab hnest, fun h => ?_⟩
  exact nested_intervals_singleton a b hab hnest (realSequenceConverges_iff _ _ |>.mpr h)

end FourVolumes.AN01
