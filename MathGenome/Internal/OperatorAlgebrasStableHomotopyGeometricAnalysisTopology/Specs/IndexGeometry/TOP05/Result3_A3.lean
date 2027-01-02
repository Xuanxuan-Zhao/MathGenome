import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ClassicalGroups

namespace IndexGeometry.TOP05.LowOrthogonal
open ClassicalGroups JointTopology.Bundles.Clutch

/-- Based sphere maps with pointwise product, at every stable rank.
In degree zero determinant identifies the component group with the signs. -/
def table : Prop :=
  componentsType ∧ lowType ∧
  (∀ n : ℕ, 5 ≤ n → ∀ b : Rim 4, ∃ L : T ℝ b n → ℤ,
    Function.Surjective L ∧ (∀ g h, L (product g h) = L g + L h) ∧
    ∀ g h, L g = L h ↔ Nonempty (g.BasedHomotopy h)) ∧
  ∀ j : ℕ, 4 ≤ j → j ≤ 6 → ∀ n : ℕ, j+2 ≤ n →
    ∀ (b : Rim (j+1)) (g h : T ℝ b n), Nonempty (g.BasedHomotopy h)

end IndexGeometry.TOP05.LowOrthogonal
