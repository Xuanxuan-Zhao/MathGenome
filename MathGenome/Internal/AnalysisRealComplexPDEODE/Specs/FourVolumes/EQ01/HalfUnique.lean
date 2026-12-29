import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Spatial

open Set Filter FourVolumes.EQ01.Spatial.Spec
open scoped Topology
namespace FourVolumes.EQ01.HalfUnique.Spec

/-- Choose any coordinate as the vertical axis. Boundary values of the ambient
representative are immaterial to the interior limit. -/
def uniqueness : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ (i : Fin n) (w : Space n → ℝ),
    let H := {x : Space n | 0 < x i}
    ContDiffOn ℝ 2 w H → (∀ x ∈ H, laplacian w x = 0) →
    (∃ M : ℝ, ∀ x ∈ H, |w x| ≤ M) →
    (∀ a : Space n, a i = 0 → Tendsto w (𝓝[H] a) (𝓝 0)) →
    ∀ x ∈ H, w x = 0

def heightCounterexample : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ i : Fin n,
    let H := {x : Space n | 0 < x i}
    let h := fun x : Space n => x i
    ContDiffOn ℝ 2 h H ∧ (∀ x ∈ H, laplacian h x = 0) ∧
    (∀ a : Space n, a i = 0 → Tendsto h (𝓝[H] a) (𝓝 0)) ∧
    (∃ x ∈ H, h x ≠ 0) ∧ (∀ M : ℝ, ∃ x ∈ H, M < h x)

end FourVolumes.EQ01.HalfUnique.Spec
