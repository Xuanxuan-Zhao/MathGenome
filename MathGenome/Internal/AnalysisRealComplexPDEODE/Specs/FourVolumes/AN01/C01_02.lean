import Mathlib.Topology.Instances.Real.Lemmas

namespace Specs.FourVolumes.AN01

open scoped Topology

def archimedean_bound : Prop :=
  ∀ x : ℝ, ∃ n : ℕ, 0 < n ∧ x < (n : ℝ)

def rational_density : Prop :=
  ∀ u v : ℝ, u < v → ∃ q : ℚ, u < (q : ℝ) ∧ (q : ℝ) < v

/-- At infinity on ℕ all indices are eventually positive. -/
def reciprocal_limit : Prop :=
  Filter.Tendsto (fun n : ℕ => 1 / (n : ℝ)) Filter.atTop (𝓝 (0 : ℝ))

end Specs.FourVolumes.AN01
