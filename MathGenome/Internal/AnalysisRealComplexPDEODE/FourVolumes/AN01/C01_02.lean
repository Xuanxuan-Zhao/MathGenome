import MathGenome.SingleVariableAnalysis.Sequences

namespace FourVolumes.AN01

open scoped Topology

theorem archimedean_bound (x : ℝ) : ∃ n : ℕ, 0 < n ∧ x < (n : ℝ) :=
  SingleVariableAnalysis.archimedean_bound x

theorem rational_density (u v : ℝ) (huv : u < v) :
    ∃ q : ℚ, u < (q : ℝ) ∧ (q : ℝ) < v :=
  SingleVariableAnalysis.rational_density u v huv

theorem reciprocal_limit :
    Filter.Tendsto (fun n : ℕ => 1 / (n : ℝ)) Filter.atTop (𝓝 (0 : ℝ)) :=
  SingleVariableAnalysis.reciprocal_limit

end FourVolumes.AN01
