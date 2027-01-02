import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.EllipticHolder

open Metric Set Filter P201Specs P201Specs.Elliptic
open scoped Topology ContDiff
namespace IndexGeometry.GEO12.RemovalSemilinear
open EllipticHolder

def regularityType : Prop :=
  ∀ {m : ℕ} (c : Space 2) (r : ℝ), 0 < r →
  ∀ (w : Fin m → Space 2 → ℝ) (F : Fin m → Jet 2 m → ℝ),
  (∀ i, ContinuousOn (w i) (ball c r)) →
  (∀ i, ContDiffOn ℝ ∞ (w i) (ball c r \ {c})) →
  (∀ i, ∀ x ∈ ball c r \ {c}, (∑ j, secondPartial (w i) j j x) = F i (jet w x)) →
  (∀ i, ∀ x ∈ ball c r \ {c}, ContDiffAt ℝ ∞ (F i) (jet w x)) →
  (∀ i, ∀ P : Fin m → Fin 2 → ℝ, ContDiffAt ℝ ∞ (F i) (c, fun j => w j c, P)) →
  ∀ B K γ : ℝ, 0 < K → 0 < γ →
  (∀ i, ∀ᶠ x in 𝓝[≠] c, |∑ j, secondPartial (w i) j j x| ≤
    B * (∑ j, ‖fderiv ℝ (w j) x‖) ^ 2) →
  (∀ i, ∀ᶠ x in 𝓝[≠] c, ‖fderiv ℝ (w i) x‖ ≤ K * dist x c ^ (γ - 1)) →
  ∀ i, ContDiffOn ℝ ∞ (w i) (ball c r)

end IndexGeometry.GEO12.RemovalSemilinear
