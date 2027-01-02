import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.WhitneyDisk
open IndexGeometry.TOP08.Whitney

open scoped ContDiff Topology
open Filter
namespace Specs.IndexGeometry.TOP08.Whitney


def lens_extension : Prop :=
  ∀ n : ℕ, ∀ x ∈ lens, ∀ f : (ℝ × ℝ) → (Fin n → ℝ),
    (∀ᶠ y in 𝓝[lens] x, ContDiffWithinAt ℝ ∞ f lens y) →
    ∃ g : (ℝ × ℝ) → (Fin n → ℝ),
      (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y) ∧ g =ᶠ[𝓝[lens] x] f

end Specs.IndexGeometry.TOP08.Whitney
